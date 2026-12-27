//! The application, as the claim sees it: it sets a session up as it likes, and then calls the session's functions in any order, with
//! any arguments. `run` makes the calls; `told` says what each of them did and what the application got from it.
use vstd::prelude::*;
use vstd::slice::slice_to_vec;
use super::builder::{octets_of, setup_for, unfit, Builder, Wishes};
use super::constants::{CIPHERKEYLEN, PSKLEN};
use super::error::{refusal, Error, InitStage};
use super::handshakestate::{answers, HandshakeState};
use super::journal::{call_of, Journal};
use super::params::NoiseParams;
use super::resolvers::BoxedCryptoResolver;
use super::stateless_transportstate::StatelessTransportState;
use super::transport_proof::{install, installs};
use super::transportstate::TransportState;
use crate::protocol::Noise::crypto::Bytes;
use crate::protocol::Noise::ledger::Ledger;
use crate::protocol::Noise::schedule::Way;
use crate::protocol::Noise::safety::{holds, standard};
use crate::protocol::Noise::session::{self, *};

verus! {

/// What the application gives the builder.
pub enum Choice<'a> {
    Psk(u8, &'a [u8; PSKLEN]),
    LocalPrivateKey(&'a [u8]),
    FixedEphemeralKey(&'a [u8]),
    Prologue(&'a [u8]),
    RemotePublicKey(&'a [u8]),
}

/// One call on the session. `room` is the size of the buffer; `ad`: the function with additional data is called.
pub enum Op {
    Write { payload: Vec<u8>, room: usize },
    Read { message: Vec<u8>, room: usize },
    SetPsk { location: usize, key: Vec<u8> },
    IntoTransport,
    IntoStateless,
    Send { ad: Option<Vec<u8>>, payload: Vec<u8>, room: usize },
    Receive { ad: Option<Vec<u8>>, message: Vec<u8>, room: usize },
    SendWith { nonce: u64, ad: Option<Vec<u8>>, payload: Vec<u8>, room: usize },
    ReceiveWith { nonce: u64, ad: Option<Vec<u8>>, message: Vec<u8>, room: usize },
    RekeyOutgoing,
    RekeyIncoming,
    RekeyManually { initiator: Option<[u8; CIPHERKEYLEN]>, responder: Option<[u8; CIPHERKEYLEN]> },
    RekeyInitiatorManually([u8; CIPHERKEYLEN]),
    RekeyResponderManually([u8; CIPHERKEYLEN]),
    SetReceivingNonce(u64),
}

pub enum Reply {
    /// The object the application holds has no such function.
    NoSuchCall,
    Done,
    /// What is in the buffer, up to the length returned.
    Octets(Vec<u8>),
    Refused(Error),
}

/// What the functions that change nothing return.
pub enum Seen {
    Handshake { initiator: bool, my_turn: bool, finished: bool, encrypted: bool, remote_static: Option<Vec<u8>>, hash: Vec<u8> },
    Transport { initiator: bool, remote_static: Option<Vec<u8>>, sending: u64, receiving: u64 },
    Stateless { initiator: bool, remote_static: Option<Vec<u8>> },
    /// A conversion was refused, and the object is gone.
    Gone,
}

pub struct Told {
    pub reply: Reply,
    /// Asked right after the call.
    pub seen: Seen,
}

pub enum Session {
    Handshake(HandshakeState),
    Transport(TransportState),
    Stateless(StatelessTransportState),
    Gone,
}

// ---- what the calls mean ----

/// What the builder is told by these choices. `None`: one of them is refused, a second value for the same thing or a psk with
/// no place.
pub open spec fn wished(v: Seq<Choice>) -> Option<Wishes>
    decreases v.len(),
{
    if v.len() == 0 {
        Some(Wishes { s: None, fixed_e: None, rs: None, prologue: None, psks: Seq::new(10, |i: int| None) })
    } else {
        match wished(v.drop_last()) {
            None => None,
            Some(w) => match v.last() {
                Choice::Psk(i, k) => if i < 10 && w.psks[i as int] is None { Some(Wishes { psks: w.psks.update(i as int, Some(k@)), ..w }) } else { None },
                Choice::LocalPrivateKey(k) => if w.s is None { Some(Wishes { s: Some(k@), ..w }) } else { None },
                Choice::FixedEphemeralKey(k) => Some(Wishes { fixed_e: Some(k@), ..w }),
                Choice::Prologue(k) => if w.prologue is None { Some(Wishes { prologue: Some(k@), ..w }) } else { None },
                Choice::RemotePublicKey(k) => if w.rs is None { Some(Wishes { rs: Some(k@), ..w }) } else { None },
            },
        }
    }
}

/// The error for the first choice that is refused.
pub open spec fn declined(v: Seq<Choice>) -> Option<Error>
    decreases v.len(),
{
    if v.len() == 0 { None } else {
        match (declined(v.drop_last()), wished(v.drop_last()), v.last()) {
            (None, Some(w), Choice::Psk(i, _)) if i >= 10 => Some(Error::Init(InitStage::ValidatePskPosition)),
            (None, Some(_), _) => if wished(v) is None { Some(Error::Init(InitStage::ParameterOverwrite)) } else { None },
            (x, _, _) => x,
        }
    }
}

pub open spec fn ad_of(ad: Option<Vec<u8>>) -> Bytes { match ad { Some(b) => b@, None => Seq::empty() } }

/// The calls of the model that an operation is: one, but for `rekey_manually`, which is one for each key it is given.
pub open spec fn calls(op: Op) -> Seq<Call> {
    match op {
        Op::Write { payload, room } => seq![Call::Write { payload: payload@, room: room as nat }],
        Op::Read { message, room } => seq![Call::Read { message: message@, room: room as nat }],
        Op::SetPsk { location, key } => seq![Call::SetPsk { at: location as nat, psk: key@ }],
        Op::IntoTransport => seq![Call::IntoTransport],
        Op::IntoStateless => seq![Call::IntoStateless],
        Op::Send { ad, payload, room } => seq![Call::Send { nonce: None, ad: ad_of(ad), payload: payload@, room: room as nat }],
        Op::Receive { ad, message, room } => seq![Call::Receive { nonce: None, ad: ad_of(ad), message: message@, room: room as nat }],
        Op::SendWith { nonce, ad, payload, room } => seq![Call::Send { nonce: Some(nonce as nat), ad: ad_of(ad), payload: payload@, room: room as nat }],
        Op::ReceiveWith { nonce, ad, message, room } => seq![Call::Receive { nonce: Some(nonce as nat), ad: ad_of(ad), message: message@, room: room as nat }],
        Op::RekeyOutgoing => seq![Call::RekeySending],
        Op::RekeyIncoming => seq![Call::RekeyReceiving],
        Op::RekeyManually { initiator, responder } => {
            let one = match initiator { Some(k) => seq![Call::Install { way: Way::ToResponder, key: k@ }], None => seq![] };
            let two = match responder { Some(k) => seq![Call::Install { way: Way::ToInitiator, key: k@ }], None => seq![] };
            one + two
        },
        Op::RekeyInitiatorManually(k) => seq![Call::Install { way: Way::ToResponder, key: k@ }],
        Op::RekeyResponderManually(k) => seq![Call::Install { way: Way::ToInitiator, key: k@ }],
        Op::SetReceivingNonce(n) => seq![Call::SetReceivingNonce(n as nat)],
    }
}

/// The object that the application holds in this phase has the function.
pub open spec fn has_call(p: Phase, op: Op) -> bool {
    match op {
        Op::Write { .. } | Op::Read { .. } | Op::SetPsk { .. } | Op::IntoTransport | Op::IntoStateless => p is Handshake,
        Op::Send { .. } | Op::Receive { .. } | Op::SetReceivingNonce(_) => p is Transport,
        Op::SendWith { .. } | Op::ReceiveWith { .. } => p is Stateless,
        _ => p is Transport || p is Stateless,
    }
}

/// The reply is the answer.
pub open spec fn replies(r: Reply, a: Answer) -> bool {
    match r {
        Reply::NoSuchCall => false,
        Reply::Done => a is Done,
        Reply::Octets(b) => a == Answer::Octets(b@),
        Reply::Refused(e) => refusal(e) is Some && a == Answer::Refused(refusal(e).unwrap()),
    }
}

pub open spec fn same_octets(v: Option<Vec<u8>>, k: Option<Bytes>) -> bool { match v { Some(b) => k == Some(b@), None => k is None } }

/// What the functions that change nothing return in the state `s`.
pub open spec fn shows(c: Setup, s: State, x: Seen) -> bool {
    match x {
        Seen::Handshake { initiator, my_turn, finished: over, encrypted, remote_static, hash } => {
            &&& s.phase is Handshake && initiator == c.initiator && my_turn == session::my_turn(c, s) && over == finished(c, s) && encrypted == keyed(s)
            &&& same_octets(remote_static, s.rs) && hash@ == handshake_hash(c, s)
        },
        Seen::Transport { initiator, remote_static, sending: a, receiving: b } => {
            &&& s.phase is Transport && initiator == c.initiator && same_octets(remote_static, s.rs)
            &&& a == sending(c, s).n && b == receiving(c, s).n
        },
        Seen::Stateless { initiator, remote_static } => s.phase is Stateless && initiator == c.initiator && same_octets(remote_static, s.rs),
        Seen::Gone => s.phase is Gone,
    }
}

// ---- a run ----

/// The state after these events.
pub open spec fn after(c: Setup, s: State, es: Seq<Event>) -> State
    decreases es.len(),
{
    if es.len() == 0 { s } else { advance(c, after(c, s, es.drop_last()), es.last()) }
}

/// The model allows each of them.
pub open spec fn legal(c: Setup, s: State, es: Seq<Event>) -> bool
    decreases es.len(),
{
    es.len() == 0 || legal(c, s, es.drop_last()) && can(c, after(c, s, es.drop_last()), es.last())
}

/// What crosses the boundary in them: the calls, and the encryptions and answers.
pub open spec fn calls_in(es: Seq<Event>) -> Seq<Msg> { Seq::new(es.len(), |i: int| call_of(es[i])) }

pub open spec fn sent_in(c: Setup, s: State, es: Seq<Event>) -> Seq<Msg>
    decreases es.len(),
{
    if es.len() == 0 { seq![] } else { sent_in(c, s, es.drop_last()) + outputs(c, after(c, s, es.drop_last()), es.last()) }
}

/// The operation was these events, and this is its reply.
pub open spec fn op_did(p: Phase, op: Op, es: Seq<Event>, r: Reply) -> bool {
    if !has_call(p, op) { es.len() == 0 && r is NoSuchCall } else {
        &&& es.len() == calls(op).len()
        &&& forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).call == calls(op)[i] && replies(r, es[i].answer)
        &&& es.len() == 0 ==> r is Done
    }
}

/// Operation `k` is the events from `cut[k]` to `cut[k + 1]`, and what the application was told after it is true then.
pub open spec fn op_at(c: Setup, es: Seq<Event>, cut: Seq<int>, ops: Seq<Op>, told: Seq<Told>, k: int) -> bool {
    &&& 0 <= cut[k] <= cut[k + 1] <= es.len()
    &&& op_did(after(c, initial(), es.take(cut[k])).phase, ops[k], es.subrange(cut[k], cut[k + 1]), told[k].reply)
    &&& shows(c, after(c, initial(), es.take(cut[k + 1])), told[k].seen)
    &&& told[k].reply is Refused && !converts(ops[k]) ==> after(c, initial(), es.take(cut[k + 1])) == after(c, initial(), es.take(cut[k]))
}

/// The two calls that take the object with them.
pub open spec fn converts(op: Op) -> bool { op is IntoTransport || op is IntoStateless }

/// Clause 3: an operation that is refused leaves the state as it was.
proof fn refused_stays(c: Setup, s: State, p: Phase, op: Op, es: Seq<Event>, r: Reply)
    requires op_did(p, op, es, r), r is Refused, !converts(op),
    ensures after(c, s, es) == s,
{
    if has_call(p, op) { stays(c, s, es); }
}

proof fn stays(c: Setup, s: State, es: Seq<Event>)
    requires forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).answer is Refused && !(es[i].call is IntoTransport) && !(es[i].call is IntoStateless),
    ensures after(c, s, es) == s,
    decreases es.len(),
{
    if es.len() > 0 { stays(c, s, es.drop_last()); assert(es.last() == es[es.len() - 1]); }
}

pub open spec fn start() -> Event { Event { call: Call::Start, draw: Draw::Not, answer: Answer::Done } }

/// The events are the start of the session and then the operations, all of them and in their order.
pub open spec fn runs(c: Setup, es: Seq<Event>, cut: Seq<int>, ops: Seq<Op>, told: Seq<Told>, n: int) -> bool {
    &&& cut.len() == n + 1 && told.len() == n && n <= ops.len()
    &&& cut[0] == 1 && cut[n] == es.len() && es.len() > 0 && es[0] == start()
    &&& forall|k: int| 0 <= k < n ==> #[trigger] op_at(c, es, cut, ops, told, k)
}

/// The journal has these events and no others.
pub open spec fn recorded(j: Journal, es: Seq<Event>) -> bool {
    let c = j.setup();
    &&& legal(c, initial(), es) && j.state() == after(c, initial(), es)
    &&& j.received@ == calls_in(es) && j.sent@ == sent_in(c, initial(), es)
}

/// Since `j0`, these events and no others were recorded.
pub open spec fn gained(j: Journal, j0: Journal, es: Seq<Event>) -> bool {
    let c = j0.setup();
    &&& j.inv() && j.setup() == c && legal(c, j0.state(), es) && j.state() == after(c, j0.state(), es)
    &&& j.received@ == j0.received@ + calls_in(es) && j.sent@ == j0.sent@ + sent_in(c, j0.state(), es)
}

proof fn gained_none(j: Journal)
    requires j.inv(),
    ensures gained(j, j, seq![]),
{
    assert(j.received@ =~= j.received@ + calls_in(seq![]));
    assert(j.sent@ =~= j.sent@ + sent_in(j.setup(), j.state(), seq![]));
}

proof fn gained_one(j: Journal, j0: Journal, e: Event)
    requires j.did(j0, e),
    ensures gained(j, j0, seq![e]),
{
    let c = j0.setup();
    let s = j0.state();
    assert(seq![e].drop_last() =~= seq![]);
    assert(calls_in(seq![e]) =~= seq![call_of(e)]);
    assert(sent_in(c, s, seq![e]) =~= outputs(c, s, e)) by { reveal_with_fuel(sent_in, 2); reveal_with_fuel(after, 2); }
    assert(after(c, s, seq![e]) == advance(c, s, e)) by { reveal_with_fuel(after, 2); }
    assert(legal(c, s, seq![e])) by { reveal_with_fuel(legal, 2); reveal_with_fuel(after, 2); }
}

/// Events after events.
proof fn joined(c: Setup, s: State, a: Seq<Event>, b: Seq<Event>)
    ensures
        after(c, s, a + b) == after(c, after(c, s, a), b),
        legal(c, s, a + b) == (legal(c, s, a) && legal(c, after(c, s, a), b)),
        calls_in(a + b) == calls_in(a) + calls_in(b),
        sent_in(c, s, a + b) == sent_in(c, s, a) + sent_in(c, after(c, s, a), b),
    decreases b.len(),
{
    hide(can);
    hide(advance);
    hide(outputs);
    assert(calls_in(a + b) =~= calls_in(a) + calls_in(b));
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(sent_in(c, s, a) + sent_in(c, after(c, s, a), b) =~= sent_in(c, s, a));
    } else {
        joined(c, s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        let x = outputs(c, after(c, s, a + b.drop_last()), b.last());
        assert((sent_in(c, s, a) + sent_in(c, after(c, s, a), b.drop_last())) + x =~= sent_in(c, s, a) + (sent_in(c, after(c, s, a), b.drop_last()) + x));
    }
}

proof fn gained_two(j: Journal, m: Journal, j0: Journal, a: Event, b: Event)
    requires m.did(j0, a), j.did(m, b),
    ensures gained(j, j0, seq![a, b]),
{
    hide(can);
    hide(advance);
    hide(outputs);
    gained_one(m, j0, a);
    gained_one(j, m, b);
    joined(j0.setup(), j0.state(), seq![a], seq![b]);
    assert(seq![a] + seq![b] =~= seq![a, b]);
    assert(j.received@ =~= j0.received@ + calls_in(seq![a, b]));
    assert(j.sent@ =~= j0.sent@ + sent_in(j0.setup(), j0.state(), seq![a, b]));
}

/// A conversion that is refused takes the session with it.
proof fn gone(j: Journal, j0: Journal, e: Event)
    requires j.did(j0, e), e.answer is Refused, e.call is IntoTransport || e.call is IntoStateless,
    ensures j.state().phase is Gone,
{
}

// ---- the calls ----

/// The session's phase, by the object that the application holds.
pub open spec fn phase_held(x: Session) -> Phase {
    match x { Session::Handshake(_) => Phase::Handshake, Session::Transport(_) => Phase::Transport, Session::Stateless(_) => Phase::Stateless, Session::Gone => Phase::Gone }
}

/// The object the application holds and the journal of its session.
pub struct Party {
    pub session: Session,
    pub journal: Tracked<Journal>,
}

impl Party {
    /// The state the log leads to.
    pub open spec fn s(self) -> State { self.journal@.state() }

    /// The same state, field by field, with its source.
    pub open spec fn state(self) -> State {
        State {
            phase: phase_held(self.session), // [code]
            pos: self.s().pos, // [replay]
            trail: self.s().trail, // [replay]
            hashed: self.s().hashed, // [replay]
            mixed: self.s().mixed, // [replay]
            n: self.s().n, // [replay]
            e: self.s().e, // [replay]
            rs: self.s().rs, // [replay]
            re: self.s().re, // [replay]
            psks: self.s().psks, // [replay]
            channels: self.s().channels, // [replay]
            sealed: self.s().sealed, // [replay]
            installed: self.s().installed, // [replay]
            given: self.s().given, // [replay]
            careless: self.s().careless, // [replay]
        }
    }

    /// How the object stands to the log (`stands` of the object in each phase).
    /// - `pos`: when: in the handshake; relation: `pattern_position`; `my_turn` is its parity.
    /// - `trail`: when: always; relation: the tokens of the messages before `pos` (`in_order`); the code does not keep them.
    /// - `hashed`: when: in the handshake; relation: `h` is the digest of these data.
    /// - `mixed`: when: always; relation: `ck` and the cipher's keys are derived from these inputs.
    /// - `n`: when: in the handshake; relation: the nonce of the symmetric state's cipher.
    /// - `e`: when: in the handshake; relation: the pair in `e`, which is on. A pair that is on and not in the model is of a message that failed.
    /// - `rs`: when: always; relation: the first octets of the buffer `rs`, on when known.
    /// - `re`: when: in the handshake; relation: as `rs`.
    /// - `psks`: when: in the handshake; relation: the array `psks`.
    /// - `channels`: when: the handshake is over; relation: the keys and nonces of the two cipher states.
    /// - `sealed`: when: always; relation: every use of the cipher; the host's ledger has these and no others.
    /// - `installed`: when: after the handshake; relation: the keys given to the manual rekey functions; the code does not keep them.
    /// - `given`: when: stateless; relation: the nonces given with messages to send; the code does not keep them.
    /// - `careless`: when: after the handshake; relation: one of these was given twice.
    pub open spec fn state_match(self) -> bool {
        let c = self.journal@.setup();
        &&& self.s() == self.state()
        &&& match self.session {
            Session::Handshake(h) => h.stands(c, self.s()),
            Session::Transport(t) => t.stands(c, self.s()),
            Session::Stateless(t) => t.stands(c, self.s()),
            Session::Gone => true,
        }
    }

    pub open spec fn ok(self) -> bool { self.journal@.inv() && self.state_match() }

    /// The operation was run once, from `old`, and nothing else was done.
    pub open spec fn ran(self, old: Party, op: Op, es: Seq<Event>, r: Reply) -> bool {
        self.ok() && gained(self.journal@, old.journal@, es) && op_did(old.s().phase, op, es, r)
    }

    /// What the functions that change nothing return.
    pub fn look(&self) -> (r: Seen)
        requires self.ok(),
        ensures shows(self.journal@.setup(), self.s(), r),
    {
        let ghost c = self.journal@.setup();
        let ghost s = self.s();
        match &self.session {
            Session::Handshake(h) => {
                proof { h.reads_as(c, s); }
                Seen::Handshake {
                    initiator: h.is_initiator(), my_turn: h.is_my_turn(), finished: h.is_handshake_finished(), encrypted: h.was_write_payload_encrypted(),
                    remote_static: copied(h.get_remote_static(Ghost(c), Ghost(s))), hash: slice_to_vec(h.get_handshake_hash(Ghost(c), Ghost(s))),
                }
            },
            Session::Transport(t) => Seen::Transport {
                initiator: t.is_initiator(), remote_static: copied(t.get_remote_static(Ghost(c), Ghost(s))), sending: t.sending_nonce(), receiving: t.receiving_nonce(),
            },
            Session::Stateless(t) => Seen::Stateless { initiator: t.is_initiator(), remote_static: copied(t.get_remote_static(Ghost(c), Ghost(s))) },
            Session::Gone => Seen::Gone,
        }
    }

    /// One operation.
    pub fn call(self, op: Op) -> (r: (Party, Reply, Ghost<Seq<Event>>))
        requires self.ok(), fits(op),
        ensures r.0.ran(self, op, r.2@, r.1),
    {
        let ghost old = self;
        let Party { session, journal: Tracked(j) } = self;
        let tracked mut j = j;
        let (session, reply, es) = match session {
            Session::Handshake(h) => call_handshake(h, op, Tracked(&mut j)),
            Session::Transport(t) => call_transport(t, op, Tracked(&mut j)),
            Session::Stateless(t) => call_stateless(t, op, Tracked(&mut j)),
            Session::Gone => {
                let ghost es = seq![];
                proof { gained_none(j); }
                (Session::Gone, Reply::NoSuchCall, Ghost(es))
            },
        };
        (Party { session, journal: Tracked(j) }, reply, es)
    }
}

/// No slice of octets is longer than this.
pub open spec fn fits(op: Op) -> bool {
    match op {
        Op::Write { payload, .. } | Op::Send { payload, .. } | Op::SendWith { payload, .. } => payload@.len() <= isize::MAX,
        _ => true,
    }
}

fn copied(k: Option<&[u8]>) -> (r: Option<Vec<u8>>)
    ensures same_octets(r, octets_of(k)),
{
    match k { Some(b) => Some(slice_to_vec(b)), None => None }
}

/// The reply of a function that writes to a buffer: the length it returns, and what is there.
fn reply_of(r: Result<usize, Error>, buffer: Vec<u8>, Ghost(a): Ghost<Answer>) -> (x: Reply)
    requires answers(r, buffer@, a),
    ensures replies(x, a),
{
    match r {
        Ok(n) => {
            let mut b = buffer;
            b.truncate(n);
            proof { assert(b@ =~= buffer@.take(n as int)); }
            Reply::Octets(b)
        },
        Err(e) => Reply::Refused(e),
    }
}

/// What a step leaves: the object stands where the log leads.
pub open spec fn left(x: Session, j: Journal) -> bool { (Party { session: x, journal: Tracked(j) }).ok() }

#[verifier::spinoff_prover]
fn call_handshake(h: HandshakeState, op: Op, Tracked(j): Tracked<&mut Journal>) -> (r: (Session, Reply, Ghost<Seq<Event>>))
    requires left(Session::Handshake(h), *old(j)), fits(op),
    ensures left(r.0, *j), gained(*j, *old(j), r.2@), op_did(Phase::Handshake, op, r.2@, r.1),
{
    hide(can);
    hide(advance);
    hide(outputs);
    hide(holds);
    let ghost j0 = *j;
    let mut h = h;
    match op {
        Op::Write { payload, room } => {
            let mut buffer = vec![0u8; room];
            let r = h.write_message(payload.as_slice(), buffer.as_mut_slice(), Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Handshake(h), reply_of(r, buffer, Ghost(j.last().answer)), Ghost(es))
        },
        Op::Read { message, room } => {
            let mut buffer = vec![0u8; room];
            let r = h.read_message(message.as_slice(), buffer.as_mut_slice(), Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Handshake(h), reply_of(r, buffer, Ghost(j.last().answer)), Ghost(es))
        },
        Op::SetPsk { location, key } => {
            let r = h.set_psk(location, key.as_slice(), Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Handshake(h), match r { Ok(_) => Reply::Done, Err(e) => Reply::Refused(e) }, Ghost(es))
        },
        Op::IntoTransport => {
            let r = h.into_transport_mode(Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            match r {
                Ok(t) => (Session::Transport(t), Reply::Done, Ghost(es)),
                Err(e) => {
                    proof { gone(*j, j0, j.last()); }
                    (Session::Gone, Reply::Refused(e), Ghost(es))
                },
            }
        },
        Op::IntoStateless => {
            let r = h.into_stateless_transport_mode(Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            match r {
                Ok(t) => (Session::Stateless(t), Reply::Done, Ghost(es)),
                Err(e) => {
                    proof { gone(*j, j0, j.last()); }
                    (Session::Gone, Reply::Refused(e), Ghost(es))
                },
            }
        },
        _ => {
            let ghost es = seq![];
            proof { gained_none(*j); }
            (Session::Handshake(h), Reply::NoSuchCall, Ghost(es))
        },
    }
}

/// `rekey_manually` is a call for each key, the initiator's first.
proof fn installed_by(j: Journal, j0: Journal, initiator: Option<[u8; CIPHERKEYLEN]>, responder: Option<[u8; CIPHERKEYLEN]>) -> (es: Seq<Event>)
    requires j0.inv(), installs(j, j0, match initiator { Some(k) => Some(k@), None => None }, match responder { Some(k) => Some(k@), None => None }),
    ensures
        gained(j, j0, es), es.len() == calls(Op::RekeyManually { initiator, responder }).len(),
        forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).call == calls(Op::RekeyManually { initiator, responder })[i] && es[i].answer is Done,
{
    hide(can);
    hide(advance);
    hide(outputs);
    match (initiator, responder) {
        (None, None) => { gained_none(j); seq![] },
        (Some(a), None) => { gained_one(j, j0, install(Way::ToResponder, a@)); seq![install(Way::ToResponder, a@)] },
        (None, Some(b)) => { gained_one(j, j0, install(Way::ToInitiator, b@)); seq![install(Way::ToInitiator, b@)] },
        (Some(a), Some(b)) => {
            let m = choose|m: Journal| #[trigger] m.did(j0, install(Way::ToResponder, a@)) && j.did(m, install(Way::ToInitiator, b@));
            gained_two(j, m, j0, install(Way::ToResponder, a@), install(Way::ToInitiator, b@));
            seq![install(Way::ToResponder, a@), install(Way::ToInitiator, b@)]
        },
    }
}

#[verifier::spinoff_prover]
fn call_transport(t: TransportState, op: Op, Tracked(j): Tracked<&mut Journal>) -> (r: (Session, Reply, Ghost<Seq<Event>>))
    requires left(Session::Transport(t), *old(j)), fits(op),
    ensures left(r.0, *j), gained(*j, *old(j), r.2@), op_did(Phase::Transport, op, r.2@, r.1),
{
    hide(can);
    hide(advance);
    hide(outputs);
    hide(holds);
    let ghost j0 = *j;
    let mut t = t;
    match op {
        Op::Send { ad, payload, room } => {
            let mut buffer = vec![0u8; room];
            let r = match ad {
                None => t.write_message(payload.as_slice(), buffer.as_mut_slice(), Tracked(j)),
                Some(ad) => t.write_message_with_additional_data(ad.as_slice(), payload.as_slice(), buffer.as_mut_slice(), Tracked(j)),
            };
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Transport(t), reply_of(r, buffer, Ghost(j.last().answer)), Ghost(es))
        },
        Op::Receive { ad, message, room } => {
            let mut buffer = vec![0u8; room];
            let r = match ad {
                None => t.read_message(message.as_slice(), buffer.as_mut_slice(), Tracked(j)),
                Some(ad) => t.read_message_with_additional_data(ad.as_slice(), message.as_slice(), buffer.as_mut_slice(), Tracked(j)),
            };
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Transport(t), reply_of(r, buffer, Ghost(j.last().answer)), Ghost(es))
        },
        op => rekey_transport(t, op, Tracked(j)),
    }
}

/// The keys and the count.
#[verifier::spinoff_prover]
fn rekey_transport(t: TransportState, op: Op, Tracked(j): Tracked<&mut Journal>) -> (r: (Session, Reply, Ghost<Seq<Event>>))
    requires left(Session::Transport(t), *old(j)),
    ensures left(r.0, *j), gained(*j, *old(j), r.2@), (op is Send || op is Receive) || op_did(Phase::Transport, op, r.2@, r.1),
{
    hide(can);
    hide(advance);
    hide(outputs);
    hide(holds);
    let ghost j0 = *j;
    let mut t = t;
    match op {
        Op::RekeyManually { initiator, responder } => {
            t.rekey_manually(initiator.as_ref(), responder.as_ref(), Tracked(j));
            let ghost es;
            proof { es = installed_by(*j, j0, initiator, responder); }
            (Session::Transport(t), Reply::Done, Ghost(es))
        },
        Op::RekeyOutgoing => {
            t.rekey_outgoing(Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Transport(t), Reply::Done, Ghost(es))
        },
        Op::RekeyIncoming => {
            t.rekey_incoming(Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Transport(t), Reply::Done, Ghost(es))
        },
        Op::RekeyInitiatorManually(k) => {
            t.rekey_initiator_manually(&k, Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Transport(t), Reply::Done, Ghost(es))
        },
        Op::RekeyResponderManually(k) => {
            t.rekey_responder_manually(&k, Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Transport(t), Reply::Done, Ghost(es))
        },
        Op::SetReceivingNonce(n) => {
            t.set_receiving_nonce(n, Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Transport(t), Reply::Done, Ghost(es))
        },
        _ => {
            let ghost es = seq![];
            proof { gained_none(*j); }
            (Session::Transport(t), Reply::NoSuchCall, Ghost(es))
        },
    }
}

#[verifier::spinoff_prover]
fn call_stateless(t: StatelessTransportState, op: Op, Tracked(j): Tracked<&mut Journal>) -> (r: (Session, Reply, Ghost<Seq<Event>>))
    requires left(Session::Stateless(t), *old(j)), fits(op),
    ensures left(r.0, *j), gained(*j, *old(j), r.2@), op_did(Phase::Stateless, op, r.2@, r.1),
{
    hide(can);
    hide(advance);
    hide(outputs);
    hide(holds);
    let ghost j0 = *j;
    let mut t = t;
    match op {
        Op::SendWith { nonce, ad, payload, room } => {
            let mut buffer = vec![0u8; room];
            let r = match ad {
                None => t.write_message(nonce, payload.as_slice(), buffer.as_mut_slice(), Tracked(j)),
                Some(ad) => t.write_message_with_additional_data(nonce, ad.as_slice(), payload.as_slice(), buffer.as_mut_slice(), Tracked(j)),
            };
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Stateless(t), reply_of(r, buffer, Ghost(j.last().answer)), Ghost(es))
        },
        Op::ReceiveWith { nonce, ad, message, room } => {
            let mut buffer = vec![0u8; room];
            let r = match ad {
                None => t.read_message(nonce, message.as_slice(), buffer.as_mut_slice(), Tracked(j)),
                Some(ad) => t.read_message_with_additional_data(nonce, ad.as_slice(), message.as_slice(), buffer.as_mut_slice(), Tracked(j)),
            };
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Stateless(t), reply_of(r, buffer, Ghost(j.last().answer)), Ghost(es))
        },
        op => rekey_stateless(t, op, Tracked(j)),
    }
}

/// The keys and the count.
#[verifier::spinoff_prover]
fn rekey_stateless(t: StatelessTransportState, op: Op, Tracked(j): Tracked<&mut Journal>) -> (r: (Session, Reply, Ghost<Seq<Event>>))
    requires left(Session::Stateless(t), *old(j)),
    ensures left(r.0, *j), gained(*j, *old(j), r.2@), (op is SendWith || op is ReceiveWith) || op_did(Phase::Stateless, op, r.2@, r.1),
{
    hide(can);
    hide(advance);
    hide(outputs);
    hide(holds);
    let ghost j0 = *j;
    let mut t = t;
    match op {
        Op::RekeyManually { initiator, responder } => {
            t.rekey_manually(initiator.as_ref(), responder.as_ref(), Tracked(j));
            let ghost es;
            proof { es = installed_by(*j, j0, initiator, responder); }
            (Session::Stateless(t), Reply::Done, Ghost(es))
        },
        Op::RekeyOutgoing => {
            t.rekey_outgoing(Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Stateless(t), Reply::Done, Ghost(es))
        },
        Op::RekeyIncoming => {
            t.rekey_incoming(Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Stateless(t), Reply::Done, Ghost(es))
        },
        Op::RekeyInitiatorManually(k) => {
            t.rekey_initiator_manually(&k, Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Stateless(t), Reply::Done, Ghost(es))
        },
        Op::RekeyResponderManually(k) => {
            t.rekey_responder_manually(&k, Tracked(j));
            let ghost es = seq![j.last()];
            proof { gained_one(*j, j0, j.last()); }
            (Session::Stateless(t), Reply::Done, Ghost(es))
        },
        _ => {
            let ghost es = seq![];
            proof { gained_none(*j); }
            (Session::Stateless(t), Reply::NoSuchCall, Ghost(es))
        },
    }
}


// ---- the run ----

/// The builder with all these choices, or the first refusal.
fn configure<'a>(params: NoiseParams, resolver: BoxedCryptoResolver, choices: Vec<Choice<'a>>) -> (r: Result<Builder<'a>, Error>)
    ensures
        match r {
            Ok(b) => b.params == params && b.resolver == resolver && wished(choices@) == Some(b.wishes()),
            Err(e) => wished(choices@) is None && declined(choices@) == Some(e),
        },
{
    let mut b = Builder::with_resolver(params, resolver);
    let mut i = 0;
    proof { assert(choices@.take(0) =~= seq![]); assert(b.wishes().psks =~= Seq::new(10, |i: int| None)); }
    while i < choices.len()
        invariant i <= choices@.len(), b.params == params, b.resolver == resolver, wished(choices@.take(i as int)) == Some(b.wishes()), declined(choices@.take(i as int)) is None,
        decreases choices@.len() - i,
    {
        let ghost w = b.wishes();
        proof { assert(choices@.take(i + 1).drop_last() =~= choices@.take(i as int)); }
        let r = match &choices[i] {
            Choice::Psk(at, k) => b.psk(*at, k),
            Choice::LocalPrivateKey(k) => b.local_private_key(k),
            Choice::FixedEphemeralKey(k) => Ok(b.fixed_ephemeral_key_for_testing_only(k)),
            Choice::Prologue(k) => b.prologue(k),
            Choice::RemotePublicKey(k) => b.remote_public_key(k),
        };
        match r {
            Ok(x) => {
                b = x;
                proof {
                    match choices@[i as int] {
                        Choice::Psk(at, k) => { assert(b.wishes().psks =~= w.psks.update(at as int, Some(k@))); },
                        _ => { assert(b.wishes().psks =~= w.psks); },
                    }
                }
            },
            Err(e) => {
                proof { stays_unwished(choices@, i + 1); }
                return Err(e);
            },
        }
        i += 1;
    }
    proof { assert(choices@.take(i as int) =~= choices@); }
    Ok(b)
}

proof fn stays_unwished(v: Seq<Choice>, n: int)
    requires 0 <= n <= v.len(), wished(v.take(n)) is None, declined(v.take(n)) is Some,
    ensures wished(v) is None, declined(v) == declined(v.take(n)),
    decreases v.len() - n,
{
    if n < v.len() {
        assert(v.take(n + 1).drop_last() =~= v.take(n));
        stays_unwished(v, n + 1);
    } else { assert(v.take(n) =~= v); }
}

pub enum Outcome {
    /// The builder refused a choice, or to build.
    NotBuilt(Error),
    /// What the session said when it was built, and what each operation gave.
    Ran { first: Seen, told: Vec<Told> },
}

/// Nothing is recorded, and nothing was asked of the host's cipher or of its generator.
pub open spec fn untouched(resolver: BoxedCryptoResolver, j: Journal) -> bool {
    j.log@.len() == 0 && j.ledger.id() == resolver.ledger() && j.ledger@.len() == 0
}

/// Everything the application did and got: the session is the one asked for, every operation was run once and in its order, each did what
/// it stands for, and no other call, encryption or answer was made.
pub open spec fn told(resolver: BoxedCryptoResolver, params: NoiseParams, choices: Seq<Choice>, initiator: bool, ops: Seq<Op>, j: Journal, o: Outcome) -> bool {
    match (wished(choices), o) {
        (None, Outcome::NotBuilt(e)) => untouched(resolver, j) && declined(choices) == Some(e),
        (Some(w), Outcome::NotBuilt(e)) => untouched(resolver, j) && unfit(resolver, params, w, initiator, e),
        (Some(w), Outcome::Ran { first, told }) => {
            let c = setup_for(resolver, params, w, initiator);
            &&& forall|e: Error| !#[trigger] unfit(resolver, params, w, initiator, e)
            &&& params.handshake.chosen() is Some && j.setup() == c && shows(c, started(c), first)
            &&& exists|es: Seq<Event>, cut: Seq<int>| recorded(j, es) && #[trigger] runs(c, es, cut, ops, told@, ops.len() as int)
        },
        (None, Outcome::Ran { .. }) => false,
    }
}

/// One more operation.
proof fn runs_on(c: Setup, es: Seq<Event>, cut: Seq<int>, ops: Seq<Op>, told: Seq<Told>, n: int, more: Seq<Event>, t: Told)
    requires
        runs(c, es, cut, ops, told, n), n < ops.len(), op_did(after(c, initial(), es).phase, ops[n], more, t.reply), shows(c, after(c, initial(), es + more), t.seen),
    ensures runs(c, es + more, cut.push((es + more).len() as int), ops, told.push(t), n + 1),
{
    hide(op_did);
    hide(shows);
    hide(advance);
    let a = es + more;
    let d = cut.push(a.len() as int);
    let u = told.push(t);
    if t.reply is Refused && !converts(ops[n]) {
        refused_stays(c, after(c, initial(), es), after(c, initial(), es).phase, ops[n], more, t.reply);
        joined(c, initial(), es, more);
    }
    assert forall|k: int| 0 <= k < n + 1 implies #[trigger] op_at(c, a, d, ops, u, k) by {
        if k < n {
            assert(op_at(c, es, cut, ops, told, k));
            assert(a.take(d[k]) =~= es.take(cut[k]));
            assert(a.take(d[k + 1]) =~= es.take(cut[k + 1]));
            assert(a.subrange(d[k], d[k + 1]) =~= es.subrange(cut[k], cut[k + 1]));
        } else {
            assert(a.take(d[k]) =~= es);
            assert(a.take(d[k + 1]) =~= a);
            assert(a.subrange(d[k], d[k + 1]) =~= more);
        }
    }
    assert(a[0] == es[0]);
}

/// The session that is asked for, built, with its start recorded.
#[verifier::spinoff_prover]
fn open<'a>(resolver: BoxedCryptoResolver, params: NoiseParams, choices: Vec<Choice<'a>>, initiator: bool, Tracked(ledger): Tracked<Ledger>)
    -> (r: Result<Party, (Tracked<Journal>, Error)>)
    requires resolver.sound(), ledger.id() == resolver.ledger(), ledger@.len() == 0,
    ensures
        match r {
            Ok(p) => {
                let w = wished(choices@).unwrap();
                let c = p.journal@.setup();
                &&& wished(choices@) is Some && c == setup_for(resolver, params, w, initiator) && standard(c) && params.handshake.chosen() is Some
                &&& forall|e: Error| !#[trigger] unfit(resolver, params, w, initiator, e)
                &&& p.ok() && p.s() == started(c) && recorded(p.journal@, seq![start()])
            },
            Err((j, e)) => j@.inv() && told(resolver, params, choices@, initiator, seq![], j@, Outcome::NotBuilt(e)),
        },
{
    let b = match configure(params, resolver, choices) {
        Ok(b) => b,
        Err(e) => {
            let tracked j;
            proof { j = Journal::new(Setup { ledger: ledger.id(), ..arbitrary() }, ledger); }
            return Err((Tracked(j), e));
        },
    };
    let tracked mut j;
    proof { j = Journal::new(b.setup(initiator), ledger); }
    let ghost j0 = j;
    let r = if initiator { b.build_initiator(Tracked(&mut j)) } else { b.build_responder(Tracked(&mut j)) };
    match r {
        Ok(h) => {
            proof {
                gained_one(j, j0, start());
                assert(j.received@ =~= calls_in(seq![start()]));
                assert(j.sent@ =~= sent_in(j.setup(), initial(), seq![start()]));
                h.starts(j.setup(), j.state());
            }
            Ok(Party { session: Session::Handshake(h), journal: Tracked(j) })
        },
        Err(e) => Err((Tracked(j), e)),
    }
}

/// The operations, one after the other.
#[verifier::spinoff_prover]
fn operate(p: Party, ops: Vec<Op>) -> (r: (Party, Vec<Told>, Ghost<Seq<Event>>, Ghost<Seq<int>>))
    requires p.ok(), recorded(p.journal@, seq![start()]), forall|i: int| 0 <= i < ops@.len() ==> fits(#[trigger] ops@[i]),
    ensures
        r.0.ok(), r.0.journal@.setup() == p.journal@.setup(), recorded(r.0.journal@, r.2@),
        runs(p.journal@.setup(), r.2@, r.3@, ops@, r.1@, ops@.len() as int),
{
    hide(can);
    hide(advance);
    hide(outputs);
    let ghost c = p.journal@.setup();
    let ghost mut es = seq![start()];
    let ghost mut cut = seq![1int];
    let mut p = p;
    let mut list: Vec<Told> = Vec::new();
    let ghost all = ops@;
    let mut ops = ops;
    ops.reverse();
    while ops.len() > 0
        invariant
            p.ok(), p.journal@.setup() == c, recorded(p.journal@, es), runs(c, es, cut, all, list@, all.len() - ops@.len()),
            forall|i: int| 0 <= i < all.len() ==> fits(#[trigger] all[i]),
            ops@.len() <= all.len(), forall|i: int| 0 <= i < ops@.len() ==> #[trigger] ops@[i] == all[all.len() - 1 - i],
        decreases ops@.len(),
    {
        let ghost n = all.len() - ops@.len();
        let op = ops.pop().unwrap();
        proof { assert(op == all[n]); }
        let (q, reply, more) = p.call(op);
        p = q;
        let seen = p.look();
        proof {
            joined(c, initial(), es, more@);
            assert(p.journal@.received@ =~= calls_in(es + more@));
            runs_on(c, es, cut, all, list@, n, more@, Told { reply, seen });
            cut = cut.push((es + more@).len() as int);
            es = es + more@;
        }
        list.push(Told { reply, seen });
    }
    (p, list, Ghost(es), Ghost(cut))
}

proof fn concluded(resolver: BoxedCryptoResolver, params: NoiseParams, choices: Seq<Choice>, initiator: bool, ops: Seq<Op>, j: Journal, first: Seen, list: Vec<Told>, es: Seq<Event>, cut: Seq<int>)
    requires
        wished(choices) is Some, j.setup() == setup_for(resolver, params, wished(choices).unwrap(), initiator), params.handshake.chosen() is Some,
        forall|e: Error| !#[trigger] unfit(resolver, params, wished(choices).unwrap(), initiator, e),
        shows(j.setup(), started(j.setup()), first), recorded(j, es), runs(j.setup(), es, cut, ops, list@, ops.len() as int),
    ensures told(resolver, params, choices, initiator, ops, j, Outcome::Ran { first, told: list }),
{
    let w = wished(choices).unwrap();
    let c = setup_for(resolver, params, w, initiator);
    assert(j.setup() == c);
    assert(shows(c, started(c), first));
    assert(exists|es: Seq<Event>, cut: Seq<int>| recorded(j, es) && #[trigger] runs(c, es, cut, ops, list@, ops.len() as int));
    let o = Outcome::Ran { first, told: list };
    assert(o->told == list);
    assert(o->first == first);
    assert(wished(choices) == Some(w));
}

/// The whole session: it is set up, built, and used.
pub fn run<'a>(resolver: BoxedCryptoResolver, params: NoiseParams, choices: Vec<Choice<'a>>, initiator: bool, ops: Vec<Op>, Tracked(ledger): Tracked<Ledger>)
    -> (r: (Tracked<Journal>, Outcome))
    requires resolver.sound(), ledger.id() == resolver.ledger(), ledger@.len() == 0, forall|i: int| 0 <= i < ops@.len() ==> fits(#[trigger] ops@[i]),
    ensures r.0@.inv(), told(resolver, params, choices@, initiator, ops@, r.0@, r.1), r.1 is Ran ==> standard(r.0@.setup()),
{
    hide(can);
    hide(advance);
    hide(outputs);
    hide(runs);
    hide(shows);
    hide(started);
    hide(setup_for);
    match open(resolver, params, choices, initiator, Tracked(ledger)) {
        Ok(p) => {
            let first = p.look();
            let (q, list, Ghost(es), Ghost(cut)) = operate(p, ops);
            proof { concluded(resolver, params, choices@, initiator, ops@, q.journal@, first, list, es, cut); }
            (q.journal, Outcome::Ran { first, told: list })
        },
        Err((j, e)) => (j, Outcome::NotBuilt(e)),
    }
}

} // verus!
