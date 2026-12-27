//! The ghost journal of one session: the calls of the application, the ephemeral keys drawn, every use of the cipher for
//! encryption, and the answers; and with it the host's ledger (`Noise/ledger.rs`), which must say the same. `encrypt`, `rekey` and
//! `draw` are the only places where the host is handed the ledger.
use vstd::prelude::*;
use super::error::Error;
use super::types::{Cipher, Dh, Random};
use super::utils::rest_kept;
use crate::protocol::ghost_log_core::*;
use crate::protocol::ghost_log_handle::{apply_all, GHist, GLog};
use crate::protocol::ghost_log_io::{recvd_gains, recvd_same, sent_gains, sent_same, IoRec};
use crate::protocol::ghost_log_local::*;
use crate::protocol::ghost_log_node::Perm;
use crate::protocol::Noise::crypto::{self, keylen, maxnonce, taglen, zeros, Bytes, Pair};
use crate::protocol::Noise::ledger::{Deed, Ledger, Use};
use crate::protocol::Noise::schedule::*;
use crate::protocol::Noise::session::*;

verus! {

pub type Log = Seq<Entry<P>>;

pub open spec fn use_of(c: Setup, x: Seal) -> Use {
    Use { key: key_octets(c.suite, c.name, x.key), nonce: x.nonce, ad: x.ad, plain: x.plain }
}

/// The calls the log says were made.
pub open spec fn rx(l: Log) -> Seq<Msg>
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else {
        let h = rx(l.drop_last());
        match l.last() { Entry::Recv(_, m) => h.push(m), _ => h }
    }
}

/// The encryptions and answers the log says were made.
pub open spec fn tx(l: Log) -> Seq<Msg>
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else {
        let h = tx(l.drop_last());
        match l.last() { Entry::Send(_, m) => h.push(m), _ => h }
    }
}

/// What the host does when a key pair is drawn: the generator of the session gives the private key, or fails.
pub open spec fn drawn(c: Setup, d: Draw) -> Seq<Deed> {
    match d {
        Draw::Not => seq![],
        Draw::Failed => seq![Deed::Fill { by: c.rng, octets: None }],
        Draw::Pair(p) => seq![Deed::Fill { by: c.rng, octets: Some(p.private) }],
    }
}

/// What the log says that the host did: the key pairs drawn, and the encryptions.
pub open spec fn deeds(c: Setup, l: Log) -> Seq<Deed>
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else {
        deeds(c, l.drop_last()) + match l.last() {
            Entry::Recv(_, Msg::In(_, d)) => drawn(c, d),
            Entry::Send(_, Msg::Seal(x)) => seq![Deed::Encrypt(use_of(c, x))],
            _ => seq![],
        }
    }
}

/// The key pair with this private key.
pub open spec fn pair_from(c: Setup, private: Bytes) -> Pair { Pair { private, public: (c.suite.dh.public)(private) } }

pub open spec fn call_of(e: Event) -> Msg { Msg::In(e.call, e.draw) }

pub open spec fn perm_of(c: Setup, s: State, e: Event) -> Perm<P> {
    Perm { label: e, post: advance(c, s, e), sends: outputs(c, s, e) }
}

/// The encryptions of one call.
#[verifier::opaque]
pub open spec fn seals_of(c: Setup, s: State, e: Event) -> Seq<Seal> { advance(c, s, e).sealed.skip(s.sealed.len() as int) }

pub tracked struct Journal {
    pub log: GLog<P>,
    pub received: GHist<Msg>,
    pub sent: GHist<Msg>,
    pub input: IoRec<Msg>,
    pub output: IoRec<Msg>,
    pub ledger: Ledger,
}

impl Journal {
    pub open spec fn state(&self) -> State { replay::<P>(self.log@) }
    pub open spec fn setup(&self) -> Setup { self.log.consts() }

    pub open spec fn io_ok(&self) -> bool {
        &&& self.received@ == rx(self.log@)
        &&& self.input@ == self.received@
        &&& self.sent@ == tx(self.log@)
        &&& self.output@ == self.sent@
    }

    /// The host did what the log says, in that order, and then this.
    pub open spec fn host_did(&self, more: Seq<Deed>) -> bool {
        self.ledger.id() == self.setup().ledger && self.ledger@ == deeds(self.setup(), self.log@) + more
    }

    /// Between calls, or in one that has not been recorded yet and has drawn `d`.
    #[verifier::opaque]
    pub open spec fn ready(&self, d: Draw) -> bool {
        &&& self.log.start() == initial()
        &&& log_inv::<P>(self.log@, self.setup())
        &&& valid::<P>(self.log@)
        &&& wf::<P>(self.log@)
        &&& self.io_ok()
        &&& fully_closed::<P>(self.log@)
        &&& self.log.perm() is None
        &&& self.host_did(drawn(self.setup(), d))
        &&& d matches Draw::Pair(p) ==> p == pair_from(self.setup(), p.private)
    }

    pub open spec fn inv(&self) -> bool { self.ready(Draw::Not) }

    /// Nothing was recorded since `old`, but for a draw.
    pub open spec fn as_before(&self, old: Journal) -> bool {
        self.log == old.log && self.received == old.received && self.sent == old.sent && self.input == old.input && self.output == old.output
    }

    /// The call `e`, begun when the journal was `old`, is being recorded, and has made the encryptions `made`.
    #[verifier::opaque]
    pub open spec fn within(&self, old: Journal, e: Event, made: Seq<Seal>) -> bool { self.noted(old, e, made) && self.host_did(seq![]) }

    /// The same of the records: the last of the encryptions may still have to be made.
    pub open spec fn noted(&self, old: Journal, e: Event, made: Seq<Seal>) -> bool {
        &&& self.log.start() == initial()
        &&& self.setup() == old.setup()
        &&& valid::<P>(self.log@)
        &&& self.io_ok()
        &&& self.log.perm() == Some(perm_of(old.setup(), old.state(), e))
        &&& self.log.owed() == Some(Seq::<((), State)>::empty())
        &&& self.state() == advance(old.setup(), old.state(), e)
        &&& made.is_prefix_of(seals_of(old.setup(), old.state(), e))
        &&& seg_sends::<P>(self.log@) == msgs(made)
        &&& recvd_gains(old.received@, self.received@, seq![call_of(e)])
        &&& sent_gains(old.sent@, self.sent@, msgs(made))
        &&& log_grows::<P>(old.log@, self.log@)
    }

    /// The one call `e` was recorded since `old`, with all it encrypted and its answer.
    pub open spec fn did(&self, old: Journal, e: Event) -> bool {
        &&& self.inv() && self.setup() == old.setup()
        &&& can(old.setup(), old.state(), e)
        &&& self.state() == advance(old.setup(), old.state(), e)
        &&& recvd_gains(old.received@, self.received@, seq![call_of(e)])
        &&& sent_gains(old.sent@, self.sent@, outputs(old.setup(), old.state(), e))
        &&& log_grows::<P>(old.log@, self.log@)
        &&& self.log@.len() > 0 && self.log@.last() == Entry::<P>::Close(e)
    }

    /// The key pair drawn in a call that is not recorded yet.
    pub open spec fn waiting(&self) -> Draw {
        let c = self.setup();
        if self.ledger@.len() == deeds(c, self.log@).len() { Draw::Not } else {
            match self.ledger@.last() { Deed::Fill { octets: Some(k), .. } => Draw::Pair(pair_from(c, k)), _ => Draw::Failed }
        }
    }

    /// The call being recorded.
    pub open spec fn now(&self) -> Event { self.log.perm().unwrap().label }

    /// The call recorded last.
    pub open spec fn last(&self) -> Event { self.log@.last()->Close_0 }

    pub proof fn new(c: Setup, tracked ledger: Ledger) -> (tracked j: Self)
        requires ledger.id() == c.ledger, ledger@.len() == 0,
        ensures j.inv(), j.state() == initial(), j.setup() == c, j.received@.len() == 0, j.sent@.len() == 0, j.log@.len() == 0, j.ledger == ledger,
    {
        reveal(Journal::ready); reveal(Journal::within); reveal(seals_of);
        let tracked log = GLog::<P>::new(c);
        GLog::<P>::lemma_spec_of(seq![], c);
        log.lemma_ok();
        let tracked received = GHist::new(seq![]);
        let tracked sent = GHist::new(seq![]);
        let tracked input = IoRec::<Msg>::new();
        let tracked output = IoRec::<Msg>::new();
        let tracked j = Journal { log, received, sent, input, output, ledger };
        assert(j.ledger@ =~= deeds(c, j.log@) + drawn(c, Draw::Not));
        j
    }

    /// The call `e` is recorded: from here on its encryptions are the ones the model gives it, and so is its answer.
    pub proof fn begin(tracked &mut self, e: Event)
        requires old(self).ready(e.draw), can(old(self).setup(), old(self).state(), e),
        ensures self.within(*old(self), e, seq![]),
    {
        reveal(Journal::ready); reveal(Journal::within); reveal(seals_of);
        let c = self.setup();
        let s = self.state();
        let l = self.log@;
        let x = Entry::<P>::Recv(0, call_of(e));
        let t = advance(c, s, e);
        let perm = perm_of(c, s, e);
        let w = seq![((), t)];
        self.log.lemma_ok();
        assert(apply_all::<P>(s, w) == t) by {
            reveal_with_fuel(apply_all, 2);
            assert(w.drop_first() =~= seq![]);
        }
        lemma_seg_open::<P>(l, x, c);
        lemma_log_grows_push::<P>(l, x);
        lemma_valid_push::<P>(l, x);
        projections(c, l, x);
        self.log.open_with(x, perm, w);
        self.received.push(call_of(e));
        self.input.cross(seq![call_of(e)]);
        assert(self.input@ =~= self.received@);
        assert(self.received@.drop_last() =~= old(self).received@);

        let l1 = self.log@;
        let set = Entry::<P>::Set((), t);
        lemma_seg_set::<P>(l1, (), t, c);
        lemma_log_grows_push::<P>(l1, set);
        lemma_log_grows_trans::<P>(l, l1, l1.push(set));
        lemma_valid_push::<P>(l1, set);
        projections(c, l1, set);
        self.log.set_next((), t);
        assert(w.drop_first() =~= seq![]);
        assert(msgs(seq![]) =~= seq![]);
        assert(Seq::<Seal>::empty() =~= seals_of(c, s, e).subrange(0, 0));
        assert(self.received@ =~= old(self).received@ + seq![call_of(e)]);
        assert(self.sent@ =~= old(self).sent@ + msgs(seq![]));
        assert(self.ledger@ =~= deeds(c, self.log@) + seq![]);
    }

    /// One encryption is recorded, before it is made: the next one of the call.
    proof fn note(tracked &mut self, old0: Journal, e: Event, made: Seq<Seal>, x: Seal)
        requires old(self).within(old0, e, made), made.push(x).is_prefix_of(seals_of(old0.setup(), old0.state(), e)),
        ensures
            self.noted(old0, e, made.push(x)), self.ledger == old(self).ledger, self.ledger.id() == old0.setup().ledger, self.setup() == old0.setup(),
            deeds(old0.setup(), self.log@) == self.ledger@.push(Deed::Encrypt(use_of(old0.setup(), x))),
    {
        reveal(Journal::ready); reveal(Journal::within); reveal(seals_of);
        let c = self.setup();
        let all = seals_of(c, old0.state(), e);
        let perm = perm_of(c, old0.state(), e);
        let n = made.len() as int;
        let l = self.log@;
        let m = Msg::Seal(x);
        let msg = Entry::<P>::Send(1, m);
        assert(all[n] == made.push(x)[n]);
        assert(perm.sends.take(n) =~= msgs(made)) by {
            assert forall|i: int| 0 <= i < n implies perm.sends[i] == #[trigger] msgs(made)[i] by { assert(all[i] == made.push(x)[i]); }
        }
        assert(perm.sends[n] == m);
        self.log.lemma_ok();
        lemma_seg_send::<P>(l, 1, m, c);
        lemma_log_grows_push::<P>(l, msg);
        lemma_log_grows_trans::<P>(old0.log@, l, l.push(msg));
        lemma_valid_push::<P>(l, msg);
        projections(c, l, msg);
        self.log.send(1, m);
        self.sent.push(m);
        self.output.cross(seq![m]);
        assert(self.output@ =~= self.sent@);
        assert(msgs(made.push(x)) =~= msgs(made).push(m));
        assert(self.sent@ =~= old0.sent@ + msgs(made.push(x)));
        assert(deeds(c, self.log@) =~= self.ledger@.push(Deed::Encrypt(use_of(c, x))));
    }

    /// The encryption that was recorded last is made.
    proof fn is_made(&self, at: At, x: Seal)
        requires
            self.noted(at.old, at.e, at.made.push(x)), self.ledger.id() == self.setup().ledger,
            self.ledger@ == deeds(self.setup(), self.log@),
        ensures at.then(*self, x),
    {
        reveal(Journal::within);
        assert(self.ledger@ =~= deeds(self.setup(), self.log@) + seq![]);
    }

    /// What was drawn in a call that is not recorded yet.
    pub proof fn waits(&self, d: Draw)
        requires self.ready(d),
        ensures self.waiting() == d,
    {
        reveal(Journal::ready);
    }

    pub proof fn begun(&self, old: Journal, e: Event, made: Seq<Seal>)
        requires self.within(old, e, made),
        ensures self.setup() == old.setup(), self.now() == e,
    {
        reveal(Journal::within);
    }

    /// A draw before the call is recorded makes no difference to where the call began.
    pub proof fn begun_from(&self, from: Journal, old: Journal, e: Event, made: Seq<Seal>)
        requires self.within(from, e, made), from.as_before(old),
        ensures self.within(old, e, made),
    {
        reveal(Journal::within);
    }

    /// The answer is recorded, and with it the call is complete.
    pub proof fn answer(tracked &mut self, old0: Journal, e: Event)
        requires
            old(self).within(old0, e, seals_of(old0.setup(), old0.state(), e)),
            can(old0.setup(), old0.state(), e),
        ensures self.did(old0, e),
    {
        reveal(Journal::ready); reveal(Journal::within); reveal(seals_of);
        let c = self.setup();
        let all = seals_of(c, old0.state(), e);
        let perm = perm_of(c, old0.state(), e);
        let l = self.log@;
        let m = Msg::Out(e.answer);
        let msg = Entry::<P>::Send(1, m);
        assert(perm.sends =~= msgs(all).push(m));
        assert(perm.sends.take(all.len() as int) =~= msgs(all));
        self.log.lemma_ok();
        lemma_seg_send::<P>(l, 1, m, c);
        lemma_log_grows_push::<P>(l, msg);
        lemma_log_grows_trans::<P>(old0.log@, l, l.push(msg));
        lemma_valid_push::<P>(l, msg);
        projections(c, l, msg);
        self.log.send(1, m);
        self.sent.push(m);
        self.output.cross(seq![m]);
        assert(self.output@ =~= self.sent@);
        assert(self.sent@ =~= old0.sent@ + perm.sends);

        let l2 = self.log@;
        let close = Entry::<P>::Close(e);
        lemma_log_grows_push::<P>(l2, close);
        lemma_log_grows_trans::<P>(old0.log@, l2, l2.push(close));
        lemma_valid_push::<P>(l2, close);
        projections(c, l2, close);
        lemma_replay_push_passive::<P>(l2, close);
        self.log.lemma_owed();
        self.log.close_done();
        self.log.lemma_ok();
        assert(self.ledger@ =~= deeds(c, self.log@) + drawn(c, Draw::Not));
    }

    /// A call that encrypts nothing, whole.
    pub proof fn whole(tracked &mut self, e: Event)
        requires
            old(self).ready(e.draw), can(old(self).setup(), old(self).state(), e),
            advance(old(self).setup(), old(self).state(), e).sealed == old(self).state().sealed,
        ensures self.did(*old(self), e),
    {
        reveal(Journal::ready); reveal(Journal::within); reveal(seals_of);
        let old0 = *self;
        assert(seals_of(self.setup(), self.state(), e) =~= seq![]);
        self.begin(e);
        self.answer(old0, e);
    }
}

pub open spec fn msgs(v: Seq<Seal>) -> Seq<Msg> { Seq::new(v.len(), |i: int| Msg::Seal(v[i])) }

proof fn projections(c: Setup, l: Log, x: Entry<P>)
    ensures
        deeds(c, l.push(x)) == deeds(c, l) + match x { Entry::Recv(_, Msg::In(_, d)) => drawn(c, d), Entry::Send(_, Msg::Seal(s)) => seq![Deed::Encrypt(use_of(c, s))], _ => seq![] },
        rx(l.push(x)) == match x { Entry::Recv(_, m) => rx(l).push(m), _ => rx(l) },
        tx(l.push(x)) == match x { Entry::Send(_, m) => tx(l).push(m), _ => tx(l) },
{
    assert(l.push(x).drop_last() =~= l);
}

/// ENCRYPT: the encryption `x`, which is the next one of the call `e`, is recorded and made.
pub fn encrypt(
    cipher: &Box<dyn Cipher>, nonce: u64, authtext: &[u8], plaintext: &[u8], out: &mut [u8],
    Tracked(j): Tracked<&mut Journal>, Ghost(at): Ghost<At>, Ghost(x): Ghost<Seal>,
) -> (r: usize)
    requires
        at.next(*old(j), x), cipher.ledger() == old(j).setup().ledger,
        use_of(old(j).setup(), x) == (Use { key: cipher.key(), nonce: nonce as nat, ad: authtext@, plain: plaintext@ }),
        old(out)@.len() >= plaintext@.len() + taglen(),
    ensures
        at.then(*j, x),
        rest_kept(out@, old(out)@, r as int), r == plaintext@.len() + taglen(),
        out@.take(r as int) == (cipher.fns().encrypt)(cipher.key(), nonce as nat, authtext@, plaintext@),
{
    proof {
        j.begun(at.old, at.e, at.made);
        j.note(at.old, at.e, at.made, x);
    }
    let r = cipher.encrypt(nonce, authtext, plaintext, out, Tracked(&mut j.ledger));
    proof { j.is_made(at, x); }
    r
}

/// REKEY, which is one more encryption.
pub fn rekey(cipher: &mut Box<dyn Cipher>, Tracked(j): Tracked<&mut Journal>, Ghost(at): Ghost<At>, Ghost(k): Ghost<Key>)
    requires
        at.next(*old(j), rekey_seal(k)), old(cipher).ledger() == old(j).setup().ledger,
        old(cipher).key() == key_octets(old(j).setup().suite, old(j).setup().name, k),
    ensures
        at.then(*j, rekey_seal(k)), cipher.fns() == old(cipher).fns(), cipher.ledger() == old(cipher).ledger(),
        cipher.key() == crypto::rekey(cipher.fns(), old(cipher).key()),
{
    proof {
        j.begun(at.old, at.e, at.made);
        j.note(at.old, at.e, at.made, rekey_seal(k));
    }
    cipher.rekey(Tracked(&mut j.ledger));
    proof { j.is_made(at, rekey_seal(k)); }
}

/// GENERATE_KEYPAIR(): the pair, or that there is none, is recorded.
pub fn draw(dh: &mut Box<dyn Dh>, rng: &mut dyn Random, Tracked(j): Tracked<&mut Journal>) -> (r: Result<(), Error>)
    requires old(j).inv(), old(dh).fns() == old(j).setup().suite.dh, old(rng).source() == old(j).setup().rng, old(rng).ledger() == old(j).setup().ledger,
    ensures
        dh.fns() == old(dh).fns(), rng.source() == old(rng).source(), rng.ledger() == old(rng).ledger(),
        j.as_before(*old(j)), j.ready(if r is Ok { Draw::Pair(dh.pair()) } else { Draw::Failed }), j.waiting() == (if r is Ok { Draw::Pair(dh.pair()) } else { Draw::Failed }),
        r is Ok ==> dh.pair().public == (dh.fns().public)(dh.pair().private),
        r matches Err(e) ==> e is Rng && dh.pair() == old(dh).pair(),
{
    proof { reveal(Journal::ready); }
    let r = dh.generate(rng, Tracked(&mut j.ledger));
    proof {
        let c = j.setup();
        let d = if r is Ok { Draw::Pair(dh.pair()) } else { Draw::Failed };
        assert(j.ledger@ =~= deeds(c, j.log@) + drawn(c, d));
        j.waits(d);
    }
    r
}

/// Where a call stands in the journal: the call `e` began when the journal was `old`, and has made the encryptions `made`.
pub struct At {
    pub old: Journal,
    pub e: Event,
    pub made: Seq<Seal>,
}

impl At {
    pub open spec fn next(self, j: Journal, x: Seal) -> bool {
        j.within(self.old, self.e, self.made) && self.made.push(x).is_prefix_of(seals_of(self.old.setup(), self.old.state(), self.e))
    }

    pub open spec fn then(self, j: Journal, x: Seal) -> bool { j.within(self.old, self.e, self.made.push(x)) }
}

} // verus!
