//! What each definition of this directory that the claim uses means, said a second time. If one of them changes, a lemma here
//! fails, so a view cannot be changed along with the code unseen. The specification's own definitions are not repeated.
use vstd::prelude::*;
use vstd::utf8::encode_utf8;
use super::builder::*;
use super::drive::*;
use super::error::{refusal, Error, InitStage, PatternProblem, Prerequisite, StateProblem};
use super::exec_bridge::*;
use super::journal::*;
use super::cipherstate::{CipherState, CipherStates, StatelessCipherState, StatelessCipherStates};
use super::handshakestate::HandshakeState;
use super::params::patterns::{has_static, messages, modified, name_of, no_problem, problem, sends_static, token, tokens, DhToken, HandshakeModifier, HandshakePattern, Token};
use super::params::{BaseChoice, CipherChoice, DHChoice, HandshakeChoice, HandshakeModifierList, HashChoice, NoiseParams};
use super::resolvers::{BoxedCryptoResolver, CryptoResolver, FallbackResolver};
use super::stateless_transportstate::StatelessTransportState;
use super::symmetricstate::{SymmetricState, SymmetricStateData};
use super::transportstate::TransportState;
use super::types::{Cipher, Dh, Random};
use super::utils::Toggle;
use crate::protocol::ghost_log_core::*;
use crate::protocol::ghost_log_handle::{GHist, GLog};
use crate::protocol::ghost_log_io::IoRec;
use crate::protocol::Noise::crypto::{Bytes, Pair};
use crate::protocol::Noise::ledger::{Deed, Ledger, Use};
use crate::protocol::Noise::pattern::{self as noise, base, with_psk, Handshake, Name};
use crate::protocol::Noise::safety::{counted_apart, in_order, no_reuse, reserved_kept, standard, theorem_noise_safe};
use crate::protocol::Noise::schedule::{key_octets, Seal, Way};
use crate::protocol::Noise::session::{self, *};

verus! {

/// The top theorem with its premises: it asks nothing else of a run, and says no less.
pub fn theorem_stated<'a>(resolver: BoxedCryptoResolver, params: NoiseParams, choices: Vec<Choice<'a>>, initiator: bool, ops: Vec<Op>, Tracked(ledger): Tracked<Ledger>)
    -> (r: (Tracked<Journal>, Outcome))
    requires
        resolver.sound(), ledger.id() == resolver.ledger(), ledger@ == Seq::<Deed>::empty(),
        forall|i: int| 0 <= i < ops@.len() ==> match #[trigger] ops@[i] {
            Op::Write { payload, .. } | Op::Send { payload, .. } | Op::SendWith { payload, .. } => payload@.len() <= isize::MAX,
            _ => true,
        },
    ensures told(resolver, params, choices@, initiator, ops@, r.0@, r.1), r.1 is Ran ==> safe(r.0@),
{
    hide(told);
    hide(safe);
    theorem_exec_snow(resolver, params, choices, initiator, ops, Tracked(ledger))
}

/// The theorem on the model, as it is used.
pub proof fn model_stated(c: Setup, tr: Seq<State>)
    requires standard(c), is_behavior::<P>(tr, c),
    ensures
        forall|i: int| 0 <= i < tr.len() ==> {
            &&& in_order(c, #[trigger] tr[i])
            &&& !tr[i].careless ==> no_reuse(tr[i])
            &&& !(tr[i].phase is Stateless) ==> counted_apart(tr[i])
            &&& reserved_kept(tr[i])
        },
{
    theorem_noise_safe(c, tr);
}

/// What is said of the whole run.
pub proof fn safe_fixed(j: Journal)
    ensures
        safe(j) == ({
            let tr = trace_of::<P>(j.log@);
            &&& standard(j.setup()) && valid::<P>(j.log@) && is_behavior::<P>(tr, j.setup()) && tr[tr.len() - 1] == j.state()
            &&& j.io_ok() && seals_in(j.sent@) == j.state().sealed && j.ledger.id() == j.setup().ledger && j.ledger@ == deeds(j.setup(), j.log@)
            &&& forall|i: int| 0 <= i < tr.len() ==> clauses(j.setup(), #[trigger] tr[i])
            &&& j.state().careless || octets_apart(j.setup(), j.state())
        }),
{
    hide(standard);
    hide(valid);
    hide(is_behavior);
    hide(trace_of);
    hide(replay);
    hide(deeds);
    hide(seals_in);
    hide(clauses);
    hide(octets_apart);
}

/// What is said of every state.
pub proof fn clauses_fixed(c: Setup, s: State, i: int, k: int)
    ensures
        clauses(c, s) == (in_order(c, s) && (s.careless || no_reuse(s)) && (s.phase is Stateless || counted_apart(s)) && reserved_kept(s)),
        // one key and one nonce, in octets: the keys were not derived in the same way
        octets_apart(c, s) && 0 <= i < s.sealed.len() && 0 <= k < s.sealed.len() && i != k && s.sealed[i].nonce == s.sealed[k].nonce
            && key_octets(c.suite, c.name, s.sealed[i].key) == key_octets(c.suite, c.name, s.sealed[k].key) ==> s.sealed[i].key != s.sealed[k].key,
{
    if octets_apart(c, s) && 0 <= i < s.sealed.len() && 0 <= k < s.sealed.len() && i != k {
        if i < k { let _ = (s.sealed[i], s.sealed[k]); } else { let _ = (s.sealed[k], s.sealed[i]); }
    }
}

/// The records: what the log says came in and went out, each once and in its order. A drawn key pair is in the call that drew it.
pub proof fn records_fixed(j: Journal, l: Log, e: Entry<P>, v: Seq<Msg>, m: Msg, x: Event)
    ensures
        j.state() == replay::<P>(j.log@), j.setup() == j.log.consts(),
        j.io_ok() == (j.received@ == rx(j.log@) && j.input@ == rx(j.log@) && j.sent@ == tx(j.log@) && j.output@ == tx(j.log@)),
        rx(seq![]) == Seq::<Msg>::empty(), tx(seq![]) == Seq::<Msg>::empty(),
        rx(l.push(e)) == (match e { Entry::Recv(_, a) => rx(l).push(a), _ => rx(l) }),
        tx(l.push(e)) == (match e { Entry::Send(_, a) => tx(l).push(a), _ => tx(l) }),
        seals_in(seq![]) == Seq::<Seal>::empty(), seals_in(v.push(m)) == (match m { Msg::Seal(a) => seals_in(v).push(a), _ => seals_in(v) }),
        call_of(x) == Msg::In(x.call, x.draw),
{
    assert(l.push(e).drop_last() =~= l);
    assert(v.push(m).drop_last() =~= v);
}

/// The host's ledger, as the log gives it: the generator of the session was asked for each key pair that was drawn, and gave its private
/// key or failed; and each encryption, in octets. Nothing else.
pub proof fn ledger_fixed(c: Setup, l: Log, e: Entry<P>, i: int)
    ensures
        deeds(c, seq![]) == Seq::<Deed>::empty(),
        deeds(c, l.push(e)) == (match e {
            Entry::Recv(_, Msg::In(_, Draw::Pair(p))) => deeds(c, l).push(Deed::Fill { by: c.rng, octets: Some(p.private) }),
            Entry::Recv(_, Msg::In(_, Draw::Failed)) => deeds(c, l).push(Deed::Fill { by: c.rng, octets: None }),
            Entry::Send(_, Msg::Seal(x)) => deeds(c, l).push(Deed::Encrypt(Use { key: key_octets(c.suite, c.name, x.key), nonce: x.nonce, ad: x.ad, plain: x.plain })),
            _ => deeds(c, l),
        }),
{
    assert(l.push(e).drop_last() =~= l);
    assert(deeds(c, l) + Seq::<Deed>::empty() =~= deeds(c, l));
    match e {
        Entry::Recv(_, Msg::In(_, d)) => { if !(d is Not) { assert(deeds(c, l) + drawn(c, d) =~= deeds(c, l).push(drawn(c, d)[0])); } },
        Entry::Send(_, Msg::Seal(x)) => { assert(deeds(c, l) + seq![Deed::Encrypt(use_of(c, x))] =~= deeds(c, l).push(Deed::Encrypt(use_of(c, x)))); },
        _ => {},
    }
}

/// What a run is: events that the model allows, from the state before the first call; the calls and all that went out are theirs.
pub proof fn run_fixed(j: Journal, c: Setup, s: State, es: Seq<Event>, e: Event)
    ensures
        after(c, s, seq![]) == s, after(c, s, es.push(e)) == advance(c, after(c, s, es), e),
        legal(c, s, seq![]), legal(c, s, es.push(e)) == (legal(c, s, es) && can(c, after(c, s, es), e)),
        sent_in(c, s, seq![]) == Seq::<Msg>::empty(), sent_in(c, s, es.push(e)) == sent_in(c, s, es) + outputs(c, after(c, s, es), e),
        calls_in(es).len() == es.len(), forall|i: int| 0 <= i < es.len() ==> #[trigger] calls_in(es)[i] == Msg::In(es[i].call, es[i].draw),
        recorded(j, es) == (legal(j.setup(), initial(), es) && j.state() == after(j.setup(), initial(), es)
            && j.received@ == calls_in(es) && j.sent@ == sent_in(j.setup(), initial(), es)),
{
    assert(es.push(e).drop_last() =~= es);
}

/// Every operation has its events, all the events belong to an operation or are the start, and they are in order.
pub proof fn operations_fixed(c: Setup, es: Seq<Event>, cut: Seq<int>, ops: Seq<Op>, t: Seq<Told>, n: int, k: int, p: Phase, op: Op, r: Reply)
    ensures
        runs(c, es, cut, ops, t, n) == (cut.len() == n + 1 && t.len() == n && n <= ops.len() && es.len() > 0
            && es[0] == (Event { call: Call::Start, draw: Draw::Not, answer: Answer::Done }) && cut[0] == 1 && cut[n] == es.len()
            && forall|k: int| 0 <= k < n ==> #[trigger] op_at(c, es, cut, ops, t, k)),
        op_at(c, es, cut, ops, t, k) == ({
            let (s, u) = (after(c, initial(), es.take(cut[k])), after(c, initial(), es.take(cut[k + 1])));
            &&& 0 <= cut[k] <= cut[k + 1] <= es.len() && op_did(s.phase, ops[k], es.subrange(cut[k], cut[k + 1]), t[k].reply) && shows(c, u, t[k].seen)
            // clause 3
            &&& t[k].reply is Refused && !(ops[k] is IntoTransport) && !(ops[k] is IntoStateless) ==> u == s
        }),
        op_did(p, op, es, r) == (if has_call(p, op) {
            es.len() == calls(op).len() && (es.len() == 0 ==> r is Done) && forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).call == calls(op)[i] && replies(r, es[i].answer)
        } else { es.len() == 0 && r is NoSuchCall }),
        has_call(p, op) == (match op {
            Op::Write { .. } | Op::Read { .. } | Op::SetPsk { .. } | Op::IntoTransport | Op::IntoStateless => p is Handshake,
            Op::Send { .. } | Op::Receive { .. } | Op::SetReceivingNonce(_) => p is Transport,
            Op::SendWith { .. } | Op::ReceiveWith { .. } => p is Stateless,
            Op::RekeyOutgoing | Op::RekeyIncoming | Op::RekeyManually { .. } | Op::RekeyInitiatorManually(_) | Op::RekeyResponderManually(_) => p is Transport || p is Stateless,
        }),
        fits(op) == (match op {
            Op::Write { payload, .. } | Op::Send { payload, .. } | Op::SendWith { payload, .. } => payload@.len() <= isize::MAX,
            _ => true,
        }),
{
}

/// The call that an operation is, with the application's own arguments.
pub proof fn calls_fixed(b: Vec<u8>, a: Vec<u8>, room: usize, n: u64, k: [u8; 32], l: [u8; 32])
    ensures
        calls(Op::Write { payload: b, room }) == seq![Call::Write { payload: b@, room: room as nat }],
        calls(Op::Read { message: b, room }) == seq![Call::Read { message: b@, room: room as nat }],
        calls(Op::SetPsk { location: room, key: b }) == seq![Call::SetPsk { at: room as nat, psk: b@ }],
        calls(Op::IntoTransport) == seq![Call::IntoTransport], calls(Op::IntoStateless) == seq![Call::IntoStateless],
        calls(Op::Send { ad: None, payload: b, room }) == seq![Call::Send { nonce: None, ad: seq![], payload: b@, room: room as nat }],
        calls(Op::Send { ad: Some(a), payload: b, room }) == seq![Call::Send { nonce: None, ad: a@, payload: b@, room: room as nat }],
        calls(Op::Receive { ad: None, message: b, room }) == seq![Call::Receive { nonce: None, ad: seq![], message: b@, room: room as nat }],
        calls(Op::Receive { ad: Some(a), message: b, room }) == seq![Call::Receive { nonce: None, ad: a@, message: b@, room: room as nat }],
        calls(Op::SendWith { nonce: n, ad: None, payload: b, room }) == seq![Call::Send { nonce: Some(n as nat), ad: seq![], payload: b@, room: room as nat }],
        calls(Op::SendWith { nonce: n, ad: Some(a), payload: b, room }) == seq![Call::Send { nonce: Some(n as nat), ad: a@, payload: b@, room: room as nat }],
        calls(Op::ReceiveWith { nonce: n, ad: None, message: b, room }) == seq![Call::Receive { nonce: Some(n as nat), ad: seq![], message: b@, room: room as nat }],
        calls(Op::ReceiveWith { nonce: n, ad: Some(a), message: b, room }) == seq![Call::Receive { nonce: Some(n as nat), ad: a@, message: b@, room: room as nat }],
        calls(Op::RekeyOutgoing) == seq![Call::RekeySending], calls(Op::RekeyIncoming) == seq![Call::RekeyReceiving],
        calls(Op::RekeyManually { initiator: None, responder: None }) == Seq::<Call>::empty(),
        calls(Op::RekeyManually { initiator: Some(k), responder: None }) == seq![Call::Install { way: Way::ToResponder, key: k@ }],
        calls(Op::RekeyManually { initiator: None, responder: Some(l) }) == seq![Call::Install { way: Way::ToInitiator, key: l@ }],
        calls(Op::RekeyManually { initiator: Some(k), responder: Some(l) }) == seq![Call::Install { way: Way::ToResponder, key: k@ }, Call::Install { way: Way::ToInitiator, key: l@ }],
        calls(Op::RekeyInitiatorManually(k)) == seq![Call::Install { way: Way::ToResponder, key: k@ }],
        calls(Op::RekeyResponderManually(k)) == seq![Call::Install { way: Way::ToInitiator, key: k@ }],
        calls(Op::SetReceivingNonce(n)) == seq![Call::SetReceivingNonce(n as nat)],
{
    assert(calls(Op::RekeyManually { initiator: None, responder: None }) =~= Seq::<Call>::empty());
    assert(calls(Op::RekeyManually { initiator: Some(k), responder: None }) =~= seq![Call::Install { way: Way::ToResponder, key: k@ }]);
    assert(calls(Op::RekeyManually { initiator: None, responder: Some(l) }) =~= seq![Call::Install { way: Way::ToInitiator, key: l@ }]);
    assert(calls(Op::RekeyManually { initiator: Some(k), responder: Some(l) }) =~= seq![Call::Install { way: Way::ToResponder, key: k@ }, Call::Install { way: Way::ToInitiator, key: l@ }]);
}

/// What the application is told is the model's answer, and every error has its own meaning.
pub proof fn replies_fixed(b: Vec<u8>, a: Answer, e: Error)
    ensures
        !replies(Reply::NoSuchCall, a), replies(Reply::Done, a) == (a is Done), replies(Reply::Octets(b), a) == (a == Answer::Octets(b@)),
        replies(Reply::Refused(e), a) ==> a is Refused,
        replies(Reply::Refused(Error::Input), a) == (a == Answer::Refused(Refusal::Input)), replies(Reply::Refused(Error::Dh), a) == (a == Answer::Refused(Refusal::Dh)),
        replies(Reply::Refused(Error::Decrypt), a) == (a == Answer::Refused(Refusal::Decrypt)), replies(Reply::Refused(Error::Rng), a) == (a == Answer::Refused(Refusal::Rng)),
        replies(Reply::Refused(Error::State(StateProblem::MissingKeyMaterial)), a) == (a == Answer::Refused(Refusal::MissingKeyMaterial)),
        replies(Reply::Refused(Error::State(StateProblem::MissingPsk)), a) == (a == Answer::Refused(Refusal::MissingPsk)),
        replies(Reply::Refused(Error::State(StateProblem::NotTurnToWrite)), a) == (a == Answer::Refused(Refusal::NotTurnToWrite)),
        replies(Reply::Refused(Error::State(StateProblem::NotTurnToRead)), a) == (a == Answer::Refused(Refusal::NotTurnToRead)),
        replies(Reply::Refused(Error::State(StateProblem::HandshakeNotFinished)), a) == (a == Answer::Refused(Refusal::HandshakeNotFinished)),
        replies(Reply::Refused(Error::State(StateProblem::HandshakeAlreadyFinished)), a) == (a == Answer::Refused(Refusal::HandshakeAlreadyFinished)),
        replies(Reply::Refused(Error::State(StateProblem::OneWay)), a) == (a == Answer::Refused(Refusal::OneWay)),
        replies(Reply::Refused(Error::State(StateProblem::Exhausted)), a) == (a == Answer::Refused(Refusal::Exhausted)),
        e is Pattern || e is Init || e is Prereq ==> !replies(Reply::Refused(e), a) && refusal(e) is None,
{
}

/// What the functions that change nothing show.
pub proof fn shown_fixed(c: Setup, s: State, i: bool, m: bool, f: bool, x: bool, k: Vec<u8>, h: Vec<u8>, a: u64, b: u64)
    ensures
        shows(c, s, Seen::Handshake { initiator: i, my_turn: m, finished: f, encrypted: x, remote_static: Some(k), hash: h }) == (s.phase is Handshake
            && i == c.initiator && m == session::my_turn(c, s) && f == (s.pos >= c.pattern.messages.len()) && x == (s.mixed.len() > 0)
            && s.rs == Some(k@) && h@ == handshake_hash(c, s)),
        shows(c, s, Seen::Handshake { initiator: i, my_turn: m, finished: f, encrypted: x, remote_static: None, hash: h }) == (s.phase is Handshake
            && i == c.initiator && m == session::my_turn(c, s) && f == (s.pos >= c.pattern.messages.len()) && x == (s.mixed.len() > 0)
            && s.rs is None && h@ == handshake_hash(c, s)),
        shows(c, s, Seen::Transport { initiator: i, remote_static: Some(k), sending: a, receiving: b })
            == (s.phase is Transport && i == c.initiator && s.rs == Some(k@) && a == sending(c, s).n && b == receiving(c, s).n),
        shows(c, s, Seen::Transport { initiator: i, remote_static: None, sending: a, receiving: b })
            == (s.phase is Transport && i == c.initiator && s.rs is None && a == sending(c, s).n && b == receiving(c, s).n),
        shows(c, s, Seen::Stateless { initiator: i, remote_static: Some(k) }) == (s.phase is Stateless && i == c.initiator && s.rs == Some(k@)),
        shows(c, s, Seen::Stateless { initiator: i, remote_static: None }) == (s.phase is Stateless && i == c.initiator && s.rs is None),
        shows(c, s, Seen::Gone) == (s.phase is Gone),
{
}

/// What the application asked for: each choice counts, and a second one for the same thing, or a psk with no place, is refused.
pub proof fn wishes_fixed(v: Seq<Choice>, x: Choice, i: u8, k: &[u8; 32], b: &[u8])
    ensures
        wished(seq![]) == Some(Wishes { s: None, fixed_e: None, rs: None, prologue: None, psks: Seq::new(10, |i: int| None) }),
        wished(v) is None ==> wished(v.push(x)) is None && declined(v.push(x)) == declined(v),
        // the error is the one for the first choice that is refused
        declined(seq![]) is None, wished(v) is Some && declined(v) is None ==> declined(v.push(x)) == (match x {
            Choice::Psk(at, _) if at >= 10 => Some(Error::Init(InitStage::ValidatePskPosition)),
            _ => if wished(v.push(x)) is None { Some(Error::Init(InitStage::ParameterOverwrite)) } else { None },
        }),
        wished(v) matches Some(w) ==> {
            &&& wished(v.push(Choice::Psk(i, k))) == (if i < 10 && w.psks[i as int] is None { Some(Wishes { psks: w.psks.update(i as int, Some(k@)), ..w }) } else { None })
            &&& wished(v.push(Choice::LocalPrivateKey(b))) == (if w.s is None { Some(Wishes { s: Some(b@), ..w }) } else { None })
            &&& wished(v.push(Choice::FixedEphemeralKey(b))) == Some(Wishes { fixed_e: Some(b@), ..w })
            &&& wished(v.push(Choice::Prologue(b))) == (if w.prologue is None { Some(Wishes { prologue: Some(b@), ..w }) } else { None })
            &&& wished(v.push(Choice::RemotePublicKey(b))) == (if w.rs is None { Some(Wishes { rs: Some(b@), ..w }) } else { None })
        },
{
    assert(v.push(x).drop_last() =~= v);
    assert(v.push(Choice::Psk(i, k)).drop_last() =~= v);
    assert(v.push(Choice::LocalPrivateKey(b)).drop_last() =~= v);
    assert(v.push(Choice::FixedEphemeralKey(b)).drop_last() =~= v);
    assert(v.push(Choice::Prologue(b)).drop_last() =~= v);
    assert(v.push(Choice::RemotePublicKey(b)).drop_last() =~= v);
}

/// The session that is built is the one asked for: its functions are the resolver's for the choices named, its key pairs those of the
/// private keys given, and nothing is replaced.
pub proof fn setup_fixed(r: BoxedCryptoResolver, p: NoiseParams, w: Wishes, initiator: bool, b: &[u8])
    ensures
        ({
            let c = setup_for(r, p, w, initiator);
            &&& c.suite.dh == r.dh_fns(p.dh) && c.suite.cipher == r.cipher_fns(p.cipher) && c.suite.hash == r.hash_fns(p.hash)
            &&& c.rng == r.rng_source() && c.ledger == r.ledger()
            &&& c.name == encode_utf8(p.name@) && c.initiator == initiator && c.rs == w.rs && c.psks == w.psks
            &&& c.prologue == (match w.prologue { Some(x) => x, None => Seq::empty() })
            &&& modified(name_of(p.handshake.pattern), p.handshake.modifiers.list@) matches Some(h) ==> c.pattern == h
            &&& c.s == (match w.s { Some(k) => Some(Pair { private: k, public: (r.dh_fns(p.dh).public)(k) }), None => None })
            &&& c.fixed_e == (match w.fixed_e { Some(k) => Some(Pair { private: k, public: (r.dh_fns(p.dh).public)(k) }), None => None })
        }),
        octets_of(None) == None::<Bytes>, octets_of(Some(b)) == Some(b@),
{
}

/// The reasons not to build a session, all of them.
pub proof fn unfit_fixed(r: BoxedCryptoResolver, p: NoiseParams, w: Wishes, i: bool, e: Error, q: PatternProblem)
    ensures
        ({
            let h = base(name_of(p.handshake.pattern));
            let f = r.dh_fns(p.dh);
            &&& unfit(r, p, w, i, Error::Prereq(Prerequisite::LocalPrivateKey)) == (w.s is None && has_static(h, i))
            &&& unfit(r, p, w, i, Error::Prereq(Prerequisite::RemotePublicKey)) == (w.rs is None && (if i { h.pre_responder.len() > 0 } else { h.pre_initiator.len() > 0 }))
            &&& unfit(r, p, w, i, Error::Init(InitStage::GetRngImpl)) == !r.has_rng() && unfit(r, p, w, i, Error::Init(InitStage::GetCipherImpl)) == !r.has_cipher(p.cipher)
            &&& unfit(r, p, w, i, Error::Init(InitStage::GetHashImpl)) == !r.has_hash(p.hash) && unfit(r, p, w, i, Error::Init(InitStage::GetDhImpl)) == !r.has_dh(p.dh)
            &&& unfit(r, p, w, i, Error::Init(InitStage::ValidateKeyLengths)) == ((w.s matches Some(k) && k.len() != f.privlen)
                || (w.fixed_e matches Some(k) && (k.len() != f.privlen || k.len() > 56)) || (w.rs matches Some(k) && k.len() != f.publen))
            &&& unfit(r, p, w, i, Error::Pattern(q)) == (problem(name_of(p.handshake.pattern), p.handshake.modifiers.list@) == Some(q))
        }),
        unfit(r, p, w, i, e) ==> e is Prereq || e is Pattern || e == Error::Init(InitStage::GetRngImpl) || e == Error::Init(InitStage::GetCipherImpl)
            || e == Error::Init(InitStage::GetHashImpl) || e == Error::Init(InitStage::GetDhImpl) || e == Error::Init(InitStage::ValidateKeyLengths),
{
}

/// The outcome: the session was asked for and is the one described, or a choice or the builder said no and nothing was recorded.
pub proof fn told_fixed(r: BoxedCryptoResolver, p: NoiseParams, v: Seq<Choice>, i: bool, ops: Seq<Op>, j: Journal, e: Error, first: Seen, t: Vec<Told>)
    ensures
        told(r, p, v, i, ops, j, Outcome::NotBuilt(e)) == (j.log@.len() == 0 && j.ledger.id() == r.ledger() && j.ledger@ == Seq::<Deed>::empty() && match wished(v) {
            Some(w) => unfit(r, p, w, i, e),
            None => declined(v) == Some(e),
        }),
        told(r, p, v, i, ops, j, Outcome::Ran { first, told: t }) == (wished(v) matches Some(w) && {
            &&& forall|e: Error| !#[trigger] unfit(r, p, w, i, e)
            &&& modified(name_of(p.handshake.pattern), p.handshake.modifiers.list@) is Some
            &&& j.setup() == setup_for(r, p, w, i) && shows(j.setup(), started(j.setup()), first)
            &&& exists|es: Seq<Event>, cut: Seq<int>| recorded(j, es) && #[trigger] runs(j.setup(), es, cut, ops, t@, ops.len() as int)
        }),
{
    assert(j.ledger@.len() == 0 ==> j.ledger@ =~= Seq::<Deed>::empty());
    let o = Outcome::Ran { first, told: t };
    assert(o->told == t && o->first == first);
}

// ---- there is nothing else in it ----

/// The objects that the application holds have these fields and no others: two that agree on them are the same. So `stands` and the
/// second statements in `contracts.rs` speak of all that a call can leave in them.
pub proof fn fields_fixed(h: HandshakeState, i: HandshakeState, t: TransportState, u: TransportState, x: StatelessTransportState, y: StatelessTransportState, b: Builder, d: Builder)
    ensures
        h.rng == i.rng && h.symmetricstate == i.symmetricstate && h.cipherstates == i.cipherstates && h.s == i.s && h.e == i.e && h.fixed_ephemeral == i.fixed_ephemeral
            && h.rs == i.rs && h.re == i.re && h.initiator == i.initiator && h.params == i.params && h.psks == i.psks && h.my_turn == i.my_turn
            && h.message_patterns == i.message_patterns && h.pattern_position == i.pattern_position ==> h == i,
        t.cipherstates == u.cipherstates && t.pattern == u.pattern && t.pub_len == u.pub_len && t.rs == u.rs && t.initiator == u.initiator ==> t == u,
        x.cipherstates == y.cipherstates && x.pattern == y.pattern && x.pub_len == y.pub_len && x.rs == y.rs && x.initiator == y.initiator ==> x == y,
        b.params == d.params && b.resolver == d.resolver && b.s == d.s && b.e_fixed == d.e_fixed && b.rs == d.rs && b.psks == d.psks && b.plog == d.plog ==> b == d,
{
}

/// The same of what these fields are made of.
pub proof fn parts_fixed(
    a: SymmetricState, b: SymmetricState, c: SymmetricStateData, d: SymmetricStateData, e: CipherState, f: CipherState, g: CipherStates, h: CipherStates,
    i: StatelessCipherState, k: StatelessCipherState, l: StatelessCipherStates, m: StatelessCipherStates, t: Toggle<[u8; 56]>, u: Toggle<[u8; 56]>,
    p: NoiseParams, q: NoiseParams, v: HandshakeChoice, w: HandshakeChoice, x: HandshakeModifierList, y: HandshakeModifierList,
)
    ensures
        a.cipherstate == b.cipherstate && a.hasher == b.hasher && a.inner == b.inner ==> a == b,
        c.h == d.h && c.ck == d.ck && c.has_key == d.has_key && c.cipher_key == d.cipher_key ==> c == d,
        e.cipher == f.cipher && e.n == f.n && e.has_key == f.has_key ==> e == f, g.0 == h.0 && g.1 == h.1 ==> g == h,
        i.cipher == k.cipher && i.has_key == k.has_key ==> i == k, l.0 == m.0 && l.1 == m.1 ==> l == m, t.inner == u.inner && t.on == u.on ==> t == u,
        p.name == q.name && p.base == q.base && p.handshake == q.handshake && p.dh == q.dh && p.cipher == q.cipher && p.hash == q.hash ==> p == q,
        v.pattern == w.pattern && v.modifiers == w.modifiers ==> v == w, x.list == y.list ==> x == y,
{
}

/// These are all the errors there are. The ones with a meaning in the model have each their own; the others come from the builder, which
/// gives an error of the first two kinds for no other reason than a key that the pattern needs, or a modifier.
pub proof fn errors_fixed(e: Error, f: Error, s: StateProblem, i: InitStage, p: Prerequisite, q: PatternProblem, r: BoxedCryptoResolver, n: NoiseParams, w: Wishes, b: bool)
    ensures
        e is Pattern || e is Init || e is Prereq || e is State || e is Input || e is Dh || e is Decrypt || e is Rng,
        s is MissingKeyMaterial || s is MissingPsk || s is NotTurnToWrite || s is NotTurnToRead || s is HandshakeNotFinished || s is HandshakeAlreadyFinished
            || s is OneWay || s is Exhausted,
        i is ValidateKeyLengths || i is ValidatePskLengths || i is ValidateCipherTypes || i is GetRngImpl || i is GetDhImpl || i is GetCipherImpl || i is GetHashImpl
            || i is ValidatePskPosition || i is ParameterOverwrite,
        p is LocalPrivateKey || p is RemotePublicKey,
        q is TooFewParameters || q is TooManyParameters || q is UnsupportedHandshakeType || q is UnsupportedBaseType || q is UnsupportedHashType || q is UnsupportedDhType
            || q is UnsupportedCipherType || q is InvalidPsk || q is DuplicateModifier || q is UnsupportedModifier,
        refusal(e) is Some && refusal(e) == refusal(f) ==> e == f,
        unfit(r, n, w, b, Error::Prereq(p)) ==> p is LocalPrivateKey && w.s is None || p is RemotePublicKey && w.rs is None,
        unfit(r, n, w, b, Error::Pattern(q)) ==> q is InvalidPsk || q is UnsupportedModifier,
{
    problems(name_of(n.handshake.pattern), n.handshake.modifiers.list@);
}

proof fn problems(p: Name, m: Seq<HandshakeModifier>)
    ensures problem(p, m) matches Some(q) ==> q is InvalidPsk || q is UnsupportedModifier,
    decreases m.len(),
{
    if m.len() > 0 { problems(p, m.drop_last()); }
}

/// These are all the parts of a protocol name that there are. No two patterns are one, and a modifier that is not a psk gives none. The
/// base has no effect on a session, and so there is only one.
pub proof fn choices_fixed(o: BaseChoice, a: HandshakePattern, b: HandshakePattern, t: Token, u: Token, d: DhToken, x: HandshakeModifier, p: Name, m: Seq<HandshakeModifier>, f: DHChoice, c: CipherChoice, h: HashChoice)
    ensures
        a is N || a is X || a is K || a is NN || a is NK || a is NX || a is XN || a is XK || a is XX || a is KN || a is KK || a is KX || a is IN
            || a is IK || a is IX || a is NK1 || a is NX1 || a is X1N || a is X1K || a is XK1 || a is X1K1 || a is X1X || a is XX1 || a is X1X1
            || a is K1N || a is K1K || a is KK1 || a is K1K1 || a is K1X || a is KX1 || a is K1X1 || a is I1N || a is I1K || a is IK1 || a is I1K1
            || a is I1X || a is IX1 || a is I1X1,
        o is Noise, name_of(a) == name_of(b) ==> a == b,
        t is E || t is S || t is Dh || t is Psk, d is Ee || d is Es || d is Se || d is Ss, token(t) == token(u) ==> t == u,
        x is Psk || x is Fallback, modified(p, m.push(x)) is Some ==> x is Psk && modified(p, m) is Some, m.len() > 0 && !(m[0] is Psk) ==> modified(p, m) is None,
        f is Curve25519 || f is Curve448, c is ChaChaPoly || c is XChaChaPoly || c is AESGCM,
        h is SHA256 || h is SHA512 || h is Blake2s || h is Blake2b || h is Blake3,
{
    assert(m.push(x).drop_last() =~= m);
    if m.len() > 0 && !(m[0] is Psk) { first_modifier(p, m); }
}

proof fn first_modifier(p: Name, m: Seq<HandshakeModifier>)
    requires m.len() > 0, !(m[0] is Psk),
    ensures modified(p, m) is None,
    decreases m.len(),
{
    if m.len() > 1 { first_modifier(p, m.drop_last()); }
}

/// The application of the claim has every function of the session's objects, and is told one of these things.
pub proof fn run_types_fixed(o: Op, c: Choice, r: Reply, s: Seen, a: Answer, x: Outcome)
    ensures
        o is Write || o is Read || o is SetPsk || o is IntoTransport || o is IntoStateless || o is Send || o is Receive || o is SendWith || o is ReceiveWith || o is RekeyOutgoing
            || o is RekeyIncoming || o is RekeyManually || o is RekeyInitiatorManually || o is RekeyResponderManually || o is SetReceivingNonce,
        c is Psk || c is LocalPrivateKey || c is FixedEphemeralKey || c is Prologue || c is RemotePublicKey,
        r is NoSuchCall || r is Done || r is Octets || r is Refused, replies(r, a) ==> !(r is NoSuchCall) && (r is Done) == (a is Done) && (r is Octets) == (a is Octets) && (r is Refused) == (a is Refused),
        s is Handshake || s is Transport || s is Stateless || s is Gone, x is NotBuilt || x is Ran,
{
}

/// The patterns are the specification's: the names, the tokens, and the modifiers, applied from left to right.
pub proof fn patterns_fixed(p: Name, m: Seq<HandshakeModifier>, n: u8, ts: Seq<Token>, ms: Seq<Vec<Token>>, i: int)
    ensures
        token(Token::E) == noise::Token::E, token(Token::S) == noise::Token::S, token(Token::Dh(DhToken::Ee)) == noise::Token::Ee,
        token(Token::Dh(DhToken::Es)) == noise::Token::Es, token(Token::Dh(DhToken::Se)) == noise::Token::Se, token(Token::Dh(DhToken::Ss)) == noise::Token::Ss,
        token(Token::Psk(n)) == noise::Token::Psk(n as nat),
        tokens(ts).len() == ts.len(), 0 <= i < ts.len() ==> tokens(ts)[i] == token(ts[i]),
        messages(ms).len() == ms.len(), 0 <= i < ms.len() ==> messages(ms)[i] == tokens(ms[i]@),
        modified(p, seq![]) == Some(base(p)), modified(p, m.push(HandshakeModifier::Fallback)) is None,
        modified(p, m.push(HandshakeModifier::Psk(n))) == (match modified(p, m) { Some(h) => with_psk(h, n as nat), None => None }),
        // why there is none: the first modifier that cannot be applied
        problem(p, seq![]) is None, problem(p, m) is None == modified(p, m) is Some,
        problem(p, m.push(HandshakeModifier::Fallback)) == (if problem(p, m) is None { Some(PatternProblem::UnsupportedModifier) } else { problem(p, m) }),
        modified(p, m) matches Some(h) ==> problem(p, m.push(HandshakeModifier::Psk(n))) == (if with_psk(h, n as nat) is None { Some(PatternProblem::InvalidPsk) } else { None }),
        modified(p, m) is None ==> problem(p, m.push(HandshakeModifier::Psk(n))) == problem(p, m),
{
    no_problem(p, m);
    assert(m.push(HandshakeModifier::Fallback).drop_last() =~= m);
    assert(m.push(HandshakeModifier::Psk(n)).drop_last() =~= m);
}

/// Each name is its own.
pub proof fn names_fixed()
    ensures
        name_of(HandshakePattern::N) is N, name_of(HandshakePattern::X) is X, name_of(HandshakePattern::K) is K,
        name_of(HandshakePattern::NN) is NN, name_of(HandshakePattern::NK) is NK, name_of(HandshakePattern::NX) is NX,
        name_of(HandshakePattern::XN) is XN, name_of(HandshakePattern::XK) is XK, name_of(HandshakePattern::XX) is XX,
        name_of(HandshakePattern::KN) is KN, name_of(HandshakePattern::KK) is KK, name_of(HandshakePattern::KX) is KX,
        name_of(HandshakePattern::IN) is IN, name_of(HandshakePattern::IK) is IK, name_of(HandshakePattern::IX) is IX,
        name_of(HandshakePattern::NK1) is NK1, name_of(HandshakePattern::NX1) is NX1, name_of(HandshakePattern::X1N) is X1N,
        name_of(HandshakePattern::X1K) is X1K, name_of(HandshakePattern::XK1) is XK1, name_of(HandshakePattern::X1K1) is X1K1,
        name_of(HandshakePattern::X1X) is X1X, name_of(HandshakePattern::XX1) is XX1, name_of(HandshakePattern::X1X1) is X1X1,
        name_of(HandshakePattern::K1N) is K1N, name_of(HandshakePattern::K1K) is K1K, name_of(HandshakePattern::KK1) is KK1,
        name_of(HandshakePattern::K1K1) is K1K1, name_of(HandshakePattern::K1X) is K1X, name_of(HandshakePattern::KX1) is KX1,
        name_of(HandshakePattern::K1X1) is K1X1, name_of(HandshakePattern::I1N) is I1N, name_of(HandshakePattern::I1K) is I1K,
        name_of(HandshakePattern::IK1) is IK1, name_of(HandshakePattern::I1K1) is I1K1, name_of(HandshakePattern::I1X) is I1X,
        name_of(HandshakePattern::IX1) is IX1, name_of(HandshakePattern::I1X1) is I1X1,
{
}

/// The initiator's messages are the first, the third and so on.
pub proof fn statics_fixed(h: Handshake)
    ensures
        has_static(h, true) == (h.pre_initiator.len() > 0 || exists|i: int, k: int| 0 <= i < h.messages.len() && i % 2 == 0 && 0 <= k < h.messages[i].len() && #[trigger] h.messages[i][k] is S),
        has_static(h, false) == (h.pre_responder.len() > 0 || exists|i: int, k: int| 0 <= i < h.messages.len() && i % 2 != 0 && 0 <= k < h.messages[i].len() && #[trigger] h.messages[i][k] is S),
{
    assert forall|i: int, k: int| 0 <= i < h.messages.len() && 0 <= k < h.messages[i].len() && #[trigger] h.messages[i][k] is S implies sends_static(h.messages[i]) by {}
}

/// Two resolvers in one: it has what either has, and may be used only when they agree.
pub proof fn fallback_fixed(x: FallbackResolver, d: DHChoice, h: HashChoice, c: CipherChoice, rng: Box<dyn Random>, pair: Box<dyn Dh>, cipher: Box<dyn Cipher>)
    ensures
        x.has_rng() == (x.preferred.has_rng() || x.fallback.has_rng()), x.has_dh(d) == (x.preferred.has_dh(d) || x.fallback.has_dh(d)),
        x.has_hash(h) == (x.preferred.has_hash(h) || x.fallback.has_hash(h)), x.has_cipher(c) == (x.preferred.has_cipher(c) || x.fallback.has_cipher(c)),
        x.sound() ==> x.dh_fns(d) == x.fallback.dh_fns(d) && x.hash_fns(h) == x.fallback.hash_fns(h) && x.cipher_fns(c) == x.fallback.cipher_fns(c),
        x.dh_fns(d) == x.preferred.dh_fns(d), x.hash_fns(h) == x.preferred.hash_fns(h), x.cipher_fns(c) == x.preferred.cipher_fns(c),
        // the preferred one, if it has one
        x.rng_source() == (if x.preferred.has_rng() { x.preferred.rng_source() } else { x.fallback.rng_source() }),
        x.dh_source(d) == (if x.preferred.has_dh(d) { x.preferred.dh_source(d) } else { x.fallback.dh_source(d) }),
        x.hash_source(h) == (if x.preferred.has_hash(h) { x.preferred.hash_source(h) } else { x.fallback.hash_source(h) }),
        x.cipher_source(c) == (if x.preferred.has_cipher(c) { x.preferred.cipher_source(c) } else { x.fallback.cipher_source(c) }),
        x.fresh_rng(rng) == (if x.preferred.has_rng() { x.preferred.fresh_rng(rng) } else { x.fallback.fresh_rng(rng) }),
        x.fresh_dh(d, pair) == (if x.preferred.has_dh(d) { x.preferred.fresh_dh(d, pair) } else { x.fallback.fresh_dh(d, pair) }),
        x.fresh_cipher(c, cipher) == (if x.preferred.has_cipher(c) { x.preferred.fresh_cipher(c, cipher) } else { x.fallback.fresh_cipher(c, cipher) }),
        x.sound() ==> x.ledger() == x.preferred.ledger() && x.ledger() == x.fallback.ledger(),
        x.preferred.sound() && x.fallback.sound() && x.preferred.ledger() == x.fallback.ledger() && (forall|a: DHChoice| #[trigger] x.preferred.dh_fns(a) == x.fallback.dh_fns(a))
            && (forall|a: HashChoice| #[trigger] x.preferred.hash_fns(a) == x.fallback.hash_fns(a))
            && (forall|a: CipherChoice| #[trigger] x.preferred.cipher_fns(a) == x.fallback.cipher_fns(a))
            && (forall|a: CipherChoice| #[trigger] x.preferred.cipher_name(a) == x.fallback.cipher_name(a)) ==> x.sound(),
{
}

} // verus!
