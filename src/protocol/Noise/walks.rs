//! Lemmas on a message read or written token by token: what one more token adds, and what the first tokens already settle.
use vstd::prelude::*;
use super::crypto::*;
use super::pattern::*;
use super::pattern::Token::*;
use super::safety::*;
use super::schedule::*;
use super::session::*;

verus! {

proof fn take_next(ts: Seq<Token>, k: int)
    requires 0 <= k < ts.len(),
    ensures ts.take(k + 1).drop_last() == ts.take(k), ts.take(k + 1).last() == ts[k], ts.take(k + 1) == ts.take(k).push(ts[k]),
{
    assert(ts.take(k + 1).drop_last() =~= ts.take(k));
    assert(ts.take(k + 1) =~= ts.take(k).push(ts[k]));
}

/// The token at `k` is written.
pub proof fn write_next(c: Setup, w: Walk, ts: Seq<Token>, e: Pair, k: int)
    requires 0 <= k < ts.len(),
    ensures
        write_tokens(c, w, ts.take(k + 1), e) == write_token(c, write_tokens(c, w, ts.take(k), e), ts[k], e),
        write_fault(c, w, ts.take(k + 1), e) == match write_fault(c, w, ts.take(k), e) {
            Some(x) => Some(x),
            None => if ts[k] is S && c.s is None { Some(Refusal::MissingKeyMaterial) } else { lacking(c, write_tokens(c, w, ts.take(k), e).s, ts[k]) },
        },
{
    take_next(ts, k);
}

pub proof fn read_next(c: Setup, w: Walk, ts: Seq<Token>, k: int)
    requires 0 <= k < ts.len(),
    ensures
        read_tokens(c, w, ts.take(k + 1)) == read_token(c, read_tokens(c, w, ts.take(k)), ts[k]),
        read_fault(c, w, ts.take(k + 1)) == match read_fault(c, w, ts.take(k)) {
            Some(x) => Some(x),
            None => unreadable(c, read_tokens(c, w, ts.take(k)), ts[k]),
        },
{
    take_next(ts, k);
}

pub proof fn size_next(c: Setup, start: bool, ts: Seq<Token>, k: int)
    requires 0 <= k < ts.len(),
    ensures
        tokens_size(c, start, ts.take(k + 1)) == tokens_size(c, start, ts.take(k)) + match ts[k] {
            E => c.suite.dh.publen,
            S => c.suite.dh.publen + if keyed_after(c, start, ts.take(k)) { taglen() } else { 0 },
            _ => 0,
        },
        keyed_after(c, start, ts.take(k + 1)) == (keyed_after(c, start, ts.take(k)) || match ts[k] { E => c.pattern.psk, S => false, _ => true }),
        forall|x: Token| #[trigger] includes(ts.take(k + 1), x) == (includes(ts.take(k), x) || x == ts[k]),
{
    take_next(ts, k);
    includes_push(ts.take(k), ts[k]);
}

/// A size that is too large already stays too large.
pub proof fn size_grows(c: Setup, start: bool, ts: Seq<Token>, k: int)
    requires 0 <= k <= ts.len(),
    ensures tokens_size(c, start, ts.take(k)) <= tokens_size(c, start, ts), keyed_after(c, start, ts.take(k)) ==> keyed_after(c, start, ts),
    decreases ts.len() - k,
{
    if k < ts.len() { size_next(c, start, ts, k); size_grows(c, start, ts, k + 1); } else { assert(ts.take(k) =~= ts); }
}

pub proof fn write_fault_stays(c: Setup, w: Walk, ts: Seq<Token>, e: Pair, k: int)
    requires 0 <= k <= ts.len(), write_fault(c, w, ts.take(k), e) is Some,
    ensures write_fault(c, w, ts, e) == write_fault(c, w, ts.take(k), e),
    decreases ts.len() - k,
{
    if k < ts.len() { write_next(c, w, ts, e, k); write_fault_stays(c, w, ts, e, k + 1); } else { assert(ts.take(k) =~= ts); }
}

pub proof fn read_fault_stays(c: Setup, w: Walk, ts: Seq<Token>, k: int)
    requires 0 <= k <= ts.len(), read_fault(c, w, ts.take(k)) is Some,
    ensures read_fault(c, w, ts) == read_fault(c, w, ts.take(k)),
    decreases ts.len() - k,
{
    if k < ts.len() { read_next(c, w, ts, k); read_fault_stays(c, w, ts, k + 1); } else { assert(ts.take(k) =~= ts); }
}

/// Before the "e", the ephemeral key makes no difference.
pub proof fn before_e(c: Setup, w: Walk, ts: Seq<Token>, e: Pair, f: Pair, k: int)
    requires 0 <= k <= ts.len(), !includes(ts.take(k), E),
    ensures write_tokens(c, w, ts.take(k), e) == write_tokens(c, w, ts.take(k), f), write_fault(c, w, ts.take(k), e) == write_fault(c, w, ts.take(k), f),
    decreases k,
{
    if k > 0 {
        size_next(c, true, ts, k - 1);
        write_next(c, w, ts, e, k - 1);
        write_next(c, w, ts, f, k - 1);
        before_e(c, w, ts, e, f, k - 1);
    }
}

/// There is a key after these tokens exactly when `keyed_after` says so.
pub proof fn write_keyed(c: Setup, w: Walk, ts: Seq<Token>, e: Pair, k: int)
    requires 0 <= k <= ts.len(),
    ensures keyed(write_tokens(c, w, ts.take(k), e).s) == keyed_after(c, keyed(w.s), ts.take(k)),
    decreases k,
{
    if k > 0 {
        size_next(c, keyed(w.s), ts, k - 1);
        write_next(c, w, ts, e, k - 1);
        write_keyed(c, w, ts, e, k - 1);
    }
}

/// A later point of a message has all the encryptions of an earlier one.
pub proof fn seals_grow(c: Setup, w: Walk, ts: Seq<Token>, e: Pair, k: int, m: int)
    requires 0 <= k <= m <= ts.len(),
    ensures write_tokens(c, w, ts.take(k), e).s.sealed.is_prefix_of(write_tokens(c, w, ts.take(m), e).s.sealed),
    decreases m - k,
{
    let a = write_tokens(c, w, ts.take(k), e).s.sealed;
    if k == m { assert(a =~= a.subrange(0, a.len() as int)); } else {
        seals_grow(c, w, ts, e, k, m - 1);
        write_next(c, w, ts, e, m - 1);
        let b = write_tokens(c, w, ts.take(m - 1), e).s.sealed;
        let d = write_tokens(c, w, ts.take(m), e).s.sealed;
        assert(a =~= d.subrange(0, a.len() as int));
    }
}

/// What a token needs besides the message.
pub open spec fn same_keys(a: State, b: State) -> bool { a.e == b.e && a.rs == b.rs && a.re == b.re && a.psks == b.psks }

/// After the "s" at `i` come only tokens that read what is there at `i`.
pub proof fn still(c: Setup, w: Walk, ts: Seq<Token>, e: Pair, i: int, k: int)
    requires message_shaped(ts), 0 <= i < k <= ts.len(), ts[i] is S,
    ensures
        same_keys(write_tokens(c, w, ts.take(k), e).s, write_tokens(c, w, ts.take(i), e).s),
        tokens_size(c, keyed(w.s), ts.take(k)) == tokens_size(c, keyed(w.s), ts.take(i + 1)),
        keyed_after(c, keyed(w.s), ts.take(i)) ==> keyed_after(c, keyed(w.s), ts.take(k)),
    decreases k,
{
    write_next(c, w, ts, e, k - 1);
    size_next(c, keyed(w.s), ts, k - 1);
    if k - 1 > i {
        still(c, w, ts, e, i, k - 1);
        assert(!(ts[k - 1] is S) && !(ts[k - 1] is E)) by { assert(ts[i] is S); }
    }
}

pub proof fn lacking_same(c: Setup, a: State, b: State, t: Token)
    requires same_keys(a, b),
    ensures lacking(c, a, t) == lacking(c, b, t),
{
}

/// Nothing is missing for the tokens after the "s": the message can be written.
pub proof fn rest_fine(c: Setup, w: Walk, ts: Seq<Token>, e: Pair, i: int, k: int)
    requires
        message_shaped(ts), 0 <= i < k <= ts.len(), ts[i] is S, c.s is Some, write_fault(c, w, ts.take(i), e) is None,
        forall|m: int| i < m < k ==> lacking(c, write_tokens(c, w, ts.take(i), e).s, #[trigger] ts[m]) is None,
    ensures write_fault(c, w, ts.take(k), e) is None,
    decreases k,
{
    hide(write_tokens); hide(write_fault); hide(lacking);
    write_next(c, w, ts, e, k - 1);
    if k - 1 == i { assert(lacking(c, write_tokens(c, w, ts.take(i), e).s, S) is None) by { reveal(lacking); } }
    if k - 1 > i {
        rest_fine(c, w, ts, e, i, k - 1);
        still(c, w, ts, e, i, k - 1);
        assert(!(ts[k - 1] is S) && !(ts[k - 1] is E)) by { assert(ts[i] is S); }
        assert(lacking(c, write_tokens(c, w, ts.take(i), e).s, ts[k - 1]) is None);
        lacking_same(c, write_tokens(c, w, ts.take(k - 1), e).s, write_tokens(c, w, ts.take(i), e).s, ts[k - 1]);
    }
}

/// Something is missing for the token `m` after the "s", and for none before it: so the message is refused.
pub proof fn rest_faulty(c: Setup, w: Walk, ts: Seq<Token>, e: Pair, i: int, m: int)
    requires
        message_shaped(ts), 0 <= i < m < ts.len(), ts[i] is S, c.s is Some, write_fault(c, w, ts.take(i), e) is None,
        forall|n: int| i < n < m ==> lacking(c, write_tokens(c, w, ts.take(i), e).s, #[trigger] ts[n]) is None,
        lacking(c, write_tokens(c, w, ts.take(i), e).s, ts[m]) is Some,
    ensures write_fault(c, w, ts, e) == lacking(c, write_tokens(c, w, ts.take(i), e).s, ts[m]),
{
    hide(write_tokens); hide(write_fault); hide(lacking);
    rest_fine(c, w, ts, e, i, m);
    still(c, w, ts, e, i, m);
    lacking_same(c, write_tokens(c, w, ts.take(m), e).s, write_tokens(c, w, ts.take(i), e).s, ts[m]);
    write_next(c, w, ts, e, m);
    assert(!(ts[m] is S) && !(ts[m] is E)) by { assert(ts[i] is S); }
    write_fault_stays(c, w, ts, e, m + 1);
}

/// The token uses the party's own ephemeral key.
pub open spec fn needs_e(c: Setup, t: Token) -> bool {
    t is Ee || t is Es && c.initiator || t is Se && !c.initiator
}

/// Where a token uses the party's own ephemeral key, there is one: in a message that is written...
pub proof fn own_e_written(c: Setup, s: State, ts: Seq<Token>, e: Pair, k: int)
    requires
        holds(c, s), shaped(c.pattern), s.phase is Handshake, !finished(c, s), my_turn(c, s), ts == present(c, s),
        0 <= k < ts.len(), !(ts[k] is Psk), !(ts[k] is E),
    ensures write_tokens(c, Walk { s, text: Seq::empty() }, ts.take(k), e).s.e is Some,
{
    write_e(c, Walk { s, text: Seq::empty() }, ts, e, k);
    if s.e is None {
        assert(includes(ts, E));
        let j = choose|j: int| 0 <= j < ts.len() && #[trigger] ts[j] == E;
        assert(message_shaped(ts));
        assert(j < k) by { if k < j { assert(only_after_psk(ts, j)); assert(ts[k] is Psk); } }
        assert(ts.take(k)[j] == E);
    }
}

/// ... and in one that is read.
pub proof fn own_e_read(c: Setup, s: State, ts: Seq<Token>, k: int)
    requires
        holds(c, s), shaped(c.pattern), s.phase is Handshake, !finished(c, s), !my_turn(c, s), ts == present(c, s),
        0 <= k < ts.len(), needs_e(c, ts[k]),
    ensures s.e is Some,
{
    if s.pos == 0 { assert(includes(ts, ts[k])); }
}

/// The party has no ephemeral key before the message that carries it.
pub proof fn no_e_before(c: Setup, s: State, ts: Seq<Token>, k: int)
    requires
        holds(c, s), shaped(c.pattern), s.phase is Handshake, !finished(c, s), my_turn(c, s), ts == present(c, s),
        0 <= k < ts.len(), ts[k] is E,
    ensures s.e is None, !includes(ts.take(k), E), !includes(ts.take(k), S),
{
    assert(includes(ts, E)) by { assert(ts[k] == E); }
    if s.pos >= 2 { assert(!includes(c.pattern.messages[s.pos as int], E)); }
    assert(only_after_psk(ts, k)) by { assert(message_shaped(ts)); assert(ts[k] is E); }
    if includes(ts.take(k), E) { let j = choose|j: int| 0 <= j < k && #[trigger] ts.take(k)[j] == E; assert(ts[j] is Psk); }
    if includes(ts.take(k), S) { let j = choose|j: int| 0 <= j < k && #[trigger] ts.take(k)[j] == S; assert(ts[j] is Psk); }
}

/// The encryptions of one call, seen from a point inside it.
pub proof fn next_made(old: Seq<Seal>, now: Seq<Seal>, x: Seal, end: Seq<Seal>)
    requires old.is_prefix_of(now), now.push(x).is_prefix_of(end),
    ensures
        now.skip(old.len() as int).push(x) == now.push(x).skip(old.len() as int),
        now.skip(old.len() as int).push(x).is_prefix_of(end.skip(old.len() as int)),
{
    let n = old.len() as int;
    assert(now.skip(n).push(x) =~= now.push(x).skip(n));
    assert(now.push(x).skip(n) =~= end.skip(n).subrange(0, now.push(x).skip(n).len() as int)) by {
        assert forall|i: int| 0 <= i < now.push(x).len() implies #[trigger] now.push(x)[i] == end[i] by { assert(end.subrange(0, now.push(x).len() as int)[i] == end[i]); }
    }
}

// ---- the call ----

pub open spec fn write_event(c: Setup, s: State, payload: Bytes, room: nat, d: Draw) -> Event {
    Event { call: Call::Write { payload, room }, draw: d, answer: Answer::Octets(written(c, s, payload, d)) }
}

pub proof fn write_event_is(c: Setup, s: State, payload: Bytes, room: nat, d: Draw)
    ensures
        write_event(c, s, payload, room, d).call == (Call::Write { payload, room }), write_event(c, s, payload, room, d).draw == d,
        write_event(c, s, payload, room, d).answer == Answer::Octets(written(c, s, payload, d)),
{
}

pub open spec fn read_event(c: Setup, s: State, message: Bytes, room: nat) -> Event {
    Event { call: Call::Read { message, room }, draw: Draw::Not, answer: Answer::Octets(payload_of(c, s, message).unwrap()) }
}

/// The message can be written: nothing is missing, it fits, and the ephemeral key was drawn if it takes one.
pub proof fn write_can(c: Setup, s: State, payload: Bytes, room: nat, d: Draw)
    requires
        s.phase is Handshake, my_turn(c, s), !finished(c, s), d matches Draw::Pair(p) ==> p.public == (c.suite.dh.public)(p.private),
        write_fault(c, Walk { s, text: Seq::empty() }, present(c, s), ephemeral(c, d)) is None,
        message_size(c, s, payload.len()) <= room, message_size(c, s, payload.len()) <= maxmsglen(),
        if includes(present(c, s), E) && c.fixed_e is None { d is Pair } else { d is Not },
    ensures can(c, s, write_event(c, s, payload, room, d)),
{
    drawn_when(present(c, s));
}

/// What `can` says of a message that is written.
pub proof fn write_could(c: Setup, s: State, payload: Bytes, room: nat, d: Draw)
    requires can(c, s, write_event(c, s, payload, room, d)),
    ensures
        write_fault(c, Walk { s, text: Seq::empty() }, present(c, s), ephemeral(c, d)) is None,
        message_size(c, s, payload.len()) <= room, message_size(c, s, payload.len()) <= maxmsglen(),
{
    let ev = write_event(c, s, payload, room, d);
    assert(!reason(c, s, ev, Refusal::NotTurnToWrite));
    assert(!reason(c, s, ev, Refusal::Input) && !reason(c, s, ev, Refusal::HandshakeAlreadyFinished));
    if let Some(x) = write_fault(c, Walk { s, text: Seq::empty() }, present(c, s), ephemeral(c, d)) {
        assert(!reason(c, s, ev, x));
        fault_kinds(c, Walk { s, text: Seq::empty() }, present(c, s), ephemeral(c, d));
    }
}

/// The reasons that come from the tokens are not the ones that have a meaning of their own.
proof fn fault_kinds(c: Setup, w: Walk, ts: Seq<Token>, e: Pair)
    ensures write_fault(c, w, ts, e) matches Some(x) ==> x is MissingKeyMaterial || x is MissingPsk || x is Dh,
    decreases ts.len(),
{
    if ts.len() > 0 { fault_kinds(c, w, ts.drop_last(), e); }
}

pub open spec fn write_refusal(payload: Bytes, room: nat, d: Draw, x: Refusal) -> Event {
    Event { call: Call::Write { payload, room }, draw: d, answer: Answer::Refused(x) }
}

/// A message that cannot be written, for the reason `x`.
pub proof fn write_cannot(c: Setup, s: State, payload: Bytes, room: nat, d: Draw, x: Refusal)
    requires
        s.phase is Handshake, no_write(c, s, payload, room, d, x), d matches Draw::Pair(p) ==> p.public == (c.suite.dh.public)(p.private),
        !(d is Not) ==> my_turn(c, s) && !finished(c, s) && includes(present(c, s), E) && c.fixed_e is None,
    ensures can(c, s, write_refusal(payload, room, d, x)),
{
    if !finished(c, s) { drawn_when(present(c, s)); }
}

/// Something is missing for one of the first `k` tokens.
pub proof fn write_lacks(c: Setup, s: State, payload: Bytes, room: nat, d: Draw, k: int)
    requires
        s.phase is Handshake, my_turn(c, s), !finished(c, s), 0 <= k <= present(c, s).len(),
        write_fault(c, Walk { s, text: Seq::empty() }, present(c, s).take(k), ephemeral(c, d)) is Some,
    ensures no_write(c, s, payload, room, d, write_fault(c, Walk { s, text: Seq::empty() }, present(c, s).take(k), ephemeral(c, d)).unwrap()),
{
    write_fault_stays(c, Walk { s, text: Seq::empty() }, present(c, s), ephemeral(c, d), k);
    fault_kinds(c, Walk { s, text: Seq::empty() }, present(c, s), ephemeral(c, d));
}

/// `contains` and `includes` are the same.
pub proof fn drawn_when(ts: Seq<Token>)
    ensures ts.contains(E) == includes(ts, E),
{
    if ts.contains(E) { let i = choose|i: int| 0 <= i < ts.len() && ts[i] == E; assert(ts[i] == E); }
}

} // verus!
