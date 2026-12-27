//! The claim: snow's Noise session, from its builder to its last message. The application's choices and calls, their order and arguments
//! are arbitrary, and so is everything that arrives from the other party. The one obligation on the environment is the host's: the
//! resolver's objects compute the functions they name, with the lengths of section 4 (`CryptoResolver::sound`), and write each
//! encryption and each use of the random number generator in the ledger.
use vstd::prelude::*;
use super::drive::*;
use super::journal::{deeds, Journal};
use super::params::NoiseParams;
use super::read_proof::{read_kinds, read_shorter};
use super::resolvers::BoxedCryptoResolver;
use crate::protocol::ghost_log_core::*;
use crate::protocol::Noise::ledger::Ledger;
use crate::protocol::Noise::safety::*;
use crate::protocol::Noise::schedule::*;
use crate::protocol::Noise::session::*;
use crate::protocol::Noise::walks::seals_grow;

verus! {

/// Clauses 1 and 2 in one state.
pub open spec fn clauses(c: Setup, s: State) -> bool {
    &&& in_order(c, s)
    &&& !s.careless ==> no_reuse(s)
    &&& !(s.phase is Stateless) ==> counted_apart(s)
    &&& reserved_kept(s)
}

/// Clause 1 in octets. Two uses of the cipher with the same key and the same nonce would have keys that were derived differently. That
/// there are no such uses is not said: it takes the assumptions in docs/ghost-log/snow/spec.md.
pub open spec fn octets_apart(c: Setup, s: State) -> bool {
    forall|i: int, j: int| #![trigger s.sealed[i], s.sealed[j]] 0 <= i < j < s.sealed.len()
        && key_octets(c.suite, c.name, s.sealed[i].key) == key_octets(c.suite, c.name, s.sealed[j].key) && s.sealed[i].nonce == s.sealed[j].nonce
        ==> s.sealed[i].key != s.sealed[j].key
}

/// The uses of the cipher for encryption among what went out.
pub open spec fn seals_in(v: Seq<Msg>) -> Seq<Seal>
    decreases v.len(),
{
    if v.len() == 0 { seq![] } else {
        match v.last() { Msg::Seal(x) => seals_in(v.drop_last()).push(x), _ => seals_in(v.drop_last()) }
    }
}

/// The session's log is a run of the model; what it says crossed is what crossed; the host's ledger says that it drew the key pairs of
/// the log, each from the session's generator, made the encryptions of the log, and did nothing else; these are the encryptions of the
/// last state; and the clauses hold in every state it goes through.
pub open spec fn safe(j: Journal) -> bool {
    let c = j.setup();
    let tr = trace_of::<P>(j.log@);
    &&& standard(c) && valid::<P>(j.log@) && is_behavior::<P>(tr, c) && tr.last() == j.state()
    &&& j.io_ok() && seals_in(j.sent@) == j.state().sealed
    &&& j.ledger.id() == c.ledger && j.ledger@ == deeds(c, j.log@)
    &&& forall|i: int| 0 <= i < tr.len() ==> clauses(c, #[trigger] tr[i])
    &&& !j.state().careless ==> octets_apart(c, j.state())
}

proof fn seals_after(v: Seq<Msg>, w: Seq<Msg>)
    ensures seals_in(v + w) == seals_in(v) + seals_in(w),
    decreases w.len(),
{
    if w.len() == 0 { assert(v + w =~= v); assert(seals_in(v) + seals_in(w) =~= seals_in(v)); } else {
        seals_after(v, w.drop_last());
        assert((v + w).drop_last() =~= v + w.drop_last());
        assert(seals_in(v + w) =~= seals_in(v) + seals_in(w));
    }
}

proof fn seals_only(v: Seq<Seal>)
    ensures seals_in(Seq::new(v.len(), |i: int| Msg::Seal(v[i]))) == v,
    decreases v.len(),
{
    let m = Seq::new(v.len(), |i: int| Msg::Seal(v[i]));
    if v.len() > 0 {
        seals_only(v.drop_last());
        assert(m.drop_last() =~= Seq::new(v.drop_last().len(), |i: int| Msg::Seal(v.drop_last()[i])));
        assert(seals_in(m) =~= v);
    } else { assert(seals_in(m) =~= v); }
}

/// A call only adds encryptions.
proof fn seals_added(c: Setup, s: State, e: Event)
    requires can(c, s, e), s.phase is New ==> s.sealed.len() == 0,
    ensures seals_in(outputs(c, s, e)) == advance(c, s, e).sealed.skip(s.sealed.len() as int), s.sealed + seals_in(outputs(c, s, e)) == advance(c, s, e).sealed,
{
    let t = advance(c, s, e);
    let new = t.sealed.skip(s.sealed.len() as int);
    let m = Seq::new(new.len(), |i: int| Msg::Seal(new[i]));
    seals_only(new);
    assert(m.push(Msg::Out(e.answer)).drop_last() =~= m);
    if !(e.answer is Refused) {
        match e.call {
            Call::Write { payload, room } => {
                assert(!reason(c, s, e, Refusal::HandshakeAlreadyFinished));
                let ts = present(c, s);
                let w = Walk { s, text: Seq::empty() };
                seals_grow(c, w, ts, ephemeral(c, e.draw), 0, ts.len() as int);
                assert(ts.take(0) =~= seq![]);
                assert(ts.take(ts.len() as int) =~= ts);
                let a = write_walk(c, s, e.draw).s.sealed;
                assert(s.sealed =~= a.take(s.sealed.len() as int));
                assert(s.sealed + new =~= t.sealed);
            },
            Call::Read { message, room } => {
                assert(!reason(c, s, e, Refusal::HandshakeAlreadyFinished) && !reason(c, s, e, Refusal::NotTurnToRead));
                let ts = present(c, s);
                let w = Walk { s, text: message };
                assert(read_fault(c, w, ts) is None) by {
                    read_kinds(c, w, ts);
                    if let Some(x) = read_fault(c, w, ts) { assert(!reason(c, s, e, x)); }
                }
                read_shorter(c, w, ts);
                assert(s.sealed + new =~= t.sealed);
            },
            Call::Send { nonce, ad, payload, room } => {
                assert(t.sealed == s.sealed.push(transport_seal(c, s, nonce, ad, payload)));
                assert(s.sealed + new =~= t.sealed);
            },
            Call::RekeySending => {
                assert(t.sealed == s.sealed.push(rekey_seal(sending(c, s).key)));
                assert(s.sealed + new =~= t.sealed);
            },
            Call::RekeyReceiving => {
                assert(t.sealed == s.sealed.push(rekey_seal(receiving(c, s).key)));
                assert(s.sealed + new =~= t.sealed);
            },
            Call::Start => { assert(s.sealed =~= seq![]); assert(s.sealed + new =~= t.sealed); },
            _ => { assert(t.sealed == s.sealed); assert(s.sealed + new =~= t.sealed); },
        }
    } else { assert(s.sealed + new =~= t.sealed); }
}

/// The encryptions of a session are those of its calls.
proof fn all_seals(c: Setup, s: State, es: Seq<Event>)
    requires legal(c, s, es), standard(c), holds(c, s),
    ensures s.sealed + seals_in(sent_in(c, s, es)) == after(c, s, es).sealed, holds(c, after(c, s, es)),
    decreases es.len(),
{
    if es.len() == 0 { assert(s.sealed + seals_in(sent_in(c, s, es)) =~= s.sealed); } else {
        let t = after(c, s, es.drop_last());
        all_seals(c, s, es.drop_last());
        seals_added(c, t, es.last());
        holds_step(c, t, es.last());
        seals_after(sent_in(c, s, es.drop_last()), outputs(c, t, es.last()));
        assert(s.sealed + (seals_in(sent_in(c, s, es.drop_last())) + seals_in(outputs(c, t, es.last()))) =~= t.sealed + seals_in(outputs(c, t, es.last())));
    }
}

/// The run ends in the state that the log leads to.
proof fn ends(l: Seq<Entry<P>>)
    requires valid::<P>(l), fully_closed::<P>(l),
    ensures trace_of::<P>(l).len() > 0, trace_of::<P>(l).last() == replay::<P>(l),
{
    if l.len() > 0 {
        let d = l.drop_last();
        assert(d.push(l.last()) =~= l);
        assert(P::enabled(replay::<P>(d), l.last()));
        if !is_close(l.last()) {
            lemma_last_boundary_push_non_close::<P>(d, l.last());
            lemma_last_boundary_is_boundary::<P>(d);
        }
        assert(boundaries::<P>(l).last() == l.len());
        assert(l.take(l.len() as int) =~= l);
    } else {
        assert(l.take(0) =~= l);
    }
}

/// The clauses hold in every state of the run.
proof fn everywhere(c: Setup, tr: Seq<State>)
    requires standard(c), is_behavior::<P>(tr, c),
    ensures forall|i: int| 0 <= i < tr.len() ==> clauses(c, #[trigger] tr[i]),
{
    hide(standard);
    hide(in_order);
    hide(no_reuse);
    hide(counted_apart);
    hide(reserved_kept);
    theorem_noise_safe(c, tr);
}

/// Every session that ran is safe.
proof fn every_session(j: Journal, es: Seq<Event>)
    requires j.inv(), standard(j.setup()), recorded(j, es),
    ensures safe(j),
{
    reveal(Journal::ready);
    let c = j.setup();
    let tr = trace_of::<P>(j.log@);
    theorem_log_refines::<P>(j.log@, c);
    ends(j.log@);
    everywhere(c, tr);
    holds_start(c);
    all_seals(c, initial(), es);
    assert(initial().sealed + seals_in(j.sent@) =~= seals_in(j.sent@));
    assert(j.ledger@ =~= deeds(c, j.log@));
    let last = tr.len() - 1;
    assert(clauses(c, tr[last]));
}

/// The run that `told` speaks of is a safe session.
proof fn ran_safely(resolver: BoxedCryptoResolver, params: NoiseParams, choices: Seq<Choice>, initiator: bool, ops: Seq<Op>, j: Journal, o: Outcome)
    requires j.inv(), standard(j.setup()), o is Ran, told(resolver, params, choices, initiator, ops, j, o),
    ensures safe(j),
{
    let c = j.setup();
    let (es, cut) = choose|es: Seq<Event>, cut: Seq<int>| recorded(j, es) && #[trigger] runs(c, es, cut, ops, o->told@, ops.len() as int);
    every_session(j, es);
}

/// The theorem. `told`: the session is the one that was asked for; every operation was run, once and in its order, and nothing else was;
/// each reply is what the model gives; one that is an error left the state as it was. `safe`: no derived key and nonce were used twice, and the
/// tokens were processed in the order of the pattern, with the two transport keys exactly at its end. `ledger` is the one in which the
/// resolver's objects write what they do; it is new.
pub fn theorem_exec_snow<'a>(
    resolver: BoxedCryptoResolver, params: NoiseParams, choices: Vec<Choice<'a>>, initiator: bool, ops: Vec<Op>, Tracked(ledger): Tracked<Ledger>,
) -> (r: (Tracked<Journal>, Outcome))
    requires resolver.sound(), ledger.id() == resolver.ledger(), ledger@.len() == 0, forall|i: int| 0 <= i < ops@.len() ==> fits(#[trigger] ops@[i]),
    ensures told(resolver, params, choices@, initiator, ops@, r.0@, r.1), r.1 is Ran ==> safe(r.0@),
{
    hide(told);
    hide(safe);
    hide(standard);
    hide(Journal::inv);
    let ghost given = choices@;
    let ghost asked = ops@;
    let (Tracked(j), o) = run(resolver, params, choices, initiator, ops, Tracked(ledger));
    proof {
        if o is Ran { ran_safely(resolver, params, given, initiator, asked, j, o); }
    }
    (Tracked(j), o)
}

} // verus!
