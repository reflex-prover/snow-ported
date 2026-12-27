//! What every run of the model guarantees, whatever the application calls: no nonce is used twice with one key (a derivation), the tokens are
//! processed in the order of the pattern, and Split() comes at its end.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::is_behavior;
use super::crypto::*;
use super::pattern::*;
use super::pattern::Token::*;
use super::schedule::*;
use super::session::*;

verus! {

// ---- the statements ----

/// Clause 1: "Reusing a nonce value for n with the same key k for encryption would be catastrophic" (section 14). Of all the uses
/// of ENCRYPT, no two have the same key and the same nonce. A key is its derivation here, not its octets.
pub open spec fn no_reuse(s: State) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.sealed.len() ==> !(#[trigger] s.sealed[i].key == #[trigger] s.sealed[j].key && s.sealed[i].nonce == s.sealed[j].nonce)
}

/// Where the party counts the messages itself, nothing the application does can make two messages share a key and a nonce. What
/// can repeat is only Rekey() of a key that the application installed twice.
pub open spec fn counted_apart(s: State) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.sealed.len() && #[trigger] s.sealed[i].key == #[trigger] s.sealed[j].key && s.sealed[i].nonce == s.sealed[j].nonce
        ==> s.sealed[i].nonce == maxnonce()
}

/// The reserved nonce is used by Rekey() only.
pub open spec fn reserved_kept(s: State) -> bool {
    forall|i: int| 0 <= i < s.sealed.len() && (#[trigger] s.sealed[i]).nonce >= maxnonce() ==> s.sealed[i] == rekey_seal(s.sealed[i].key)
}

pub open spec fn flat(ms: Seq<Seq<Token>>) -> Seq<Token>
    decreases ms.len(),
{
    if ms.len() == 0 { Seq::empty() } else { flat(ms.drop_last()) + ms.last() }
}

/// Clause 2: the tokens processed are those of the first messages of the pattern, in order and none left out, and the keys of
/// Split() are there exactly when all messages are done, made of everything that was mixed in.
pub open spec fn in_order(c: Setup, s: State) -> bool {
    &&& s.pos <= c.pattern.messages.len()
    &&& s.trail == flat(c.pattern.messages.take(s.pos as int))
    &&& !(s.phase is New) ==> (s.channels is Some <==> s.pos == c.pattern.messages.len())
    &&& s.phase is Handshake && s.channels is Some ==> s.channels == Some(split(s))
}

/// The setups the claim is about: a pattern of the specification, with any psk modifiers it admits.
pub open spec fn standard(c: Setup) -> bool {
    exists|p: Name, psks: Seq<nat>| #[trigger] patterned(p, psks) == Some(c.pattern)
}

// ---- the shape of the patterns ----

pub open spec fn only_after_psk(ts: Seq<Token>, k: int) -> bool { forall|j: int| 0 <= j < k ==> (#[trigger] ts[j]) is Psk }

/// An "e" comes first, but for a "psk"; there is at most one "s", with no "e" after it.
pub open spec fn message_shaped(ts: Seq<Token>) -> bool {
    &&& forall|k: int| 0 <= k < ts.len() && (#[trigger] ts[k]) is E ==> only_after_psk(ts, k)
    &&& forall|j: int, k: int| 0 <= j < k < ts.len() && (#[trigger] ts[j]) is S ==> !((#[trigger] ts[k]) is S) && !(ts[k] is E)
    &&& forall|k: int| 0 <= k < ts.len() ==> ((#[trigger] ts[k]) matches Psk(i) ==> i <= 4)
}

pub open spec fn includes(ts: Seq<Token>, t: Token) -> bool { exists|k: int| 0 <= k < ts.len() && #[trigger] ts[k] == t }

/// A pre-message names the static key or nothing.
pub open spec fn pre_shaped(ts: Seq<Token>) -> bool { ts.len() == 0 || ts.len() == 1 && ts[0] is S }

pub open spec fn shaped(h: Handshake) -> bool {
    &&& pre_shaped(h.pre_initiator) && pre_shaped(h.pre_responder)
    &&& 1 <= h.messages.len() <= 4
    &&& forall|i: int| 0 <= i < h.messages.len() ==> message_shaped(#[trigger] h.messages[i])
    &&& includes(h.messages[0], E) && !includes(h.messages[0], Ee) && !includes(h.messages[0], Se)
    &&& h.messages.len() > 1 ==> includes(h.messages[1], E)
    &&& forall|i: int| 2 <= i < h.messages.len() ==> !includes(#[trigger] h.messages[i], E)
}

proof fn base_shaped(p: Name)
    ensures shaped(base(p)),
{
    let h = base(p);
    assert(h.messages[0][0] is E);
    if h.messages.len() > 1 { assert(h.messages[1][0] is E); }
}

proof fn with_psk_shaped(h: Handshake, n: nat)
    requires shaped(h),
    ensures with_psk(h, n) matches Some(g) ==> shaped(g) && g.messages.len() == h.messages.len() && g.oneway == h.oneway && g.psk
        && g.pre_initiator == h.pre_initiator && g.pre_responder == h.pre_responder,
{
    if let Some(g) = with_psk(h, n) {
        let at = if n == 0 { 0 } else { n - 1 };
        let m = h.messages[at];
        let t = g.messages[at];
        let d: int = if n == 0 { 1 } else { 0 };
        assert forall|k: int| 0 <= k < m.len() implies t[k + d] == #[trigger] m[k] by {}
        assert forall|k: int| 0 <= k < t.len() implies (#[trigger] t[k]) == (if 0 <= k - d < m.len() { m[k - d] } else { Psk(n) }) by {}
        assert(message_shaped(t)) by {
            assert(message_shaped(m));
            assert forall|k: int| 0 <= k < t.len() && (#[trigger] t[k]) is E implies only_after_psk(t, k) by {
                assert(m[k - d] is E);
                assert forall|j: int| 0 <= j < k implies (#[trigger] t[j]) is Psk by { if j >= d { assert(m[j - d] is Psk); } }
            }
            assert forall|j: int, k: int| 0 <= j < k < t.len() && (#[trigger] t[j]) is S implies !((#[trigger] t[k]) is S) && !(t[k] is E) by {
                assert(m[j - d] is S);
                if k - d < m.len() { assert(m[k - d] == t[k]); }
            }
        }
        assert forall|i: int| 0 <= i < g.messages.len() implies message_shaped(#[trigger] g.messages[i]) by { if i != at { assert(g.messages[i] == h.messages[i]); } }
        assert forall|x: Token| !(x is Psk) implies #[trigger] includes(t, x) == includes(m, x) by {
            if includes(m, x) { let k = choose|k: int| 0 <= k < m.len() && #[trigger] m[k] == x; assert(t[k + d] == x); }
            if includes(t, x) { let k = choose|k: int| 0 <= k < t.len() && #[trigger] t[k] == x; assert(m[k - d] == x); }
        }
        assert forall|i: int| 2 <= i < g.messages.len() implies !includes(#[trigger] g.messages[i], E) by { assert(!includes(h.messages[i], E)); }
    }
}

pub proof fn patterned_shaped(p: Name, psks: Seq<nat>)
    ensures patterned(p, psks) matches Some(h) ==> shaped(h),
    decreases psks.len(),
{
    if psks.len() == 0 { base_shaped(p); } else {
        patterned_shaped(p, psks.drop_last());
        if let Some(h) = patterned(p, psks.drop_last()) { with_psk_shaped(h, psks.last()); }
    }
}

pub proof fn standard_shaped(c: Setup)
    requires standard(c),
    ensures shaped(c.pattern),
{
    let (p, psks) = choose|p: Name, psks: Seq<nat>| #[trigger] patterned(p, psks) == Some(c.pattern);
    patterned_shaped(p, psks);
}

// ---- the invariant ----

/// A key under what Rekey() made of it.
pub open spec fn root(k: Key) -> Key
    decreases k,
{
    match k { Key::Rekeyed(x) => root(*x), _ => k }
}

pub open spec fn depth(k: Key) -> nat
    decreases k,
{
    match k { Key::Rekeyed(x) => depth(*x) + 1, _ => 0 }
}

pub open spec fn apart(sealed: Seq<Seal>, i: int, j: int) -> bool { !(sealed[i].key == sealed[j].key && sealed[i].nonce == sealed[j].nonce) }

/// In the handshake every key that was used is made of the first inputs of the present one, and the present one was used with
/// smaller nonces.
pub open spec fn handshake_seal(s: State, x: Seal) -> bool {
    &&& x.key matches Key::Handshake(m) && m.is_prefix_of(s.mixed)
    &&& x.key == Key::Handshake(s.mixed) ==> x.nonce < s.n
    &&& x.nonce < maxnonce()
}

pub open spec fn handshake_inv(s: State) -> bool {
    &&& forall|i: int| 0 <= i < s.sealed.len() ==> handshake_seal(s, #[trigger] s.sealed[i])
    &&& no_reuse(s)
}

/// The roots a key after the handshake can have.
pub open spec fn rooted(s: State, k: Key) -> bool {
    match root(k) { Key::Transport(m, _) => m == s.mixed, Key::Manual(b) => s.installed.contains(b), _ => false }
}

pub open spec fn transport_seal_ok(c: Setup, s: State, x: Seal) -> bool {
    let (a, b) = (sending(c, s), receiving(c, s));
    &&& !(x.key is Handshake) ==> rooted(s, x.key)
    &&& x.nonce >= maxnonce() ==> x == rekey_seal(x.key) && !(x.key is Handshake)
    &&& !s.careless ==> {
        &&& root(x.key) == root(a.key) ==> depth(x.key) <= depth(a.key)
        &&& root(x.key) == root(b.key) ==> depth(x.key) <= depth(b.key)
        &&& x.key != b.key
        &&& x.key == a.key ==> x.nonce < maxnonce() && (if s.phase is Stateless { s.given.contains(x.nonce) } else { x.nonce < a.n })
    }
    &&& !(s.phase is Stateless) && !(x.key is Handshake) && x.nonce < maxnonce() ==> x.nonce < a.n
}

pub open spec fn transport_inv(c: Setup, s: State) -> bool {
    let (a, b) = (sending(c, s), receiving(c, s));
    &&& s.channels is Some && rooted(s, a.key) && rooted(s, b.key)
    &&& !s.careless ==> root(a.key) != root(b.key)
    &&& forall|i: int| 0 <= i < s.sealed.len() ==> transport_seal_ok(c, s, #[trigger] s.sealed[i])
    &&& !s.careless ==> no_reuse(s)
    &&& !(s.phase is Stateless) ==> counted_apart(s)
}

/// The party has its ephemeral key from the end of its first message on, and not before.
pub open spec fn ephemeral_there(c: Setup, s: State) -> bool { s.e is Some <==> s.pos >= (if c.initiator { 1int } else { 2 }) }

pub open spec fn holds(c: Setup, s: State) -> bool {
    &&& in_order(c, s)
    &&& match s.phase {
        Phase::New => s == initial(),
        Phase::Handshake | Phase::Gone => {
            &&& handshake_inv(s) && s.n <= 2 * s.pos && ephemeral_there(c, s) && s.psks.len() == c.psks.len()
            &&& s.installed.len() == 0 && s.given.len() == 0 && !s.careless
        },
        _ => transport_inv(c, s),
    }
}

// ---- one message ----

/// The invariant in the middle of a message, `done` tokens into it.
pub open spec fn walking(c: Setup, s: State, w: State, done: Seq<Token>) -> bool {
    &&& handshake_inv(w) && w.n <= s.n + (if includes(done, S) { 1int } else { 0 })
    &&& w.trail == s.trail + done
    &&& w.pos == s.pos && w.phase == s.phase && w.psks == s.psks && w.channels == s.channels
    &&& w.installed == s.installed && w.given == s.given && w.careless == s.careless
    &&& s.sealed.is_prefix_of(w.sealed)
}

pub proof fn includes_push(ts: Seq<Token>, t: Token)
    ensures forall|x: Token| #[trigger] includes(ts.push(t), x) == (includes(ts, x) || x == t),
{
    assert forall|x: Token| #[trigger] includes(ts.push(t), x) == (includes(ts, x) || x == t) by {
        if includes(ts, x) { let k = choose|k: int| 0 <= k < ts.len() && #[trigger] ts[k] == x; assert(ts.push(t)[k] == x); }
        if x == t { assert(ts.push(t)[ts.len() as int] == x); }
        if includes(ts.push(t), x) { let k = choose|k: int| 0 <= k < ts.push(t).len() && #[trigger] ts.push(t)[k] == x; if k < ts.len() { assert(ts[k] == x); } }
    }
}

/// A new input of the chaining key makes a key that was never used.
proof fn mixed_inv(s: State, t: State, m: Mix)
    requires handshake_inv(s), t.mixed == s.mixed.push(m), t.sealed == s.sealed,
    ensures handshake_inv(t),
{
    assert forall|i: int| 0 <= i < t.sealed.len() implies handshake_seal(t, #[trigger] t.sealed[i]) by {
        assert(handshake_seal(s, s.sealed[i]));
        let k = s.sealed[i].key->Handshake_0;
        assert(k =~= t.mixed.subrange(0, k.len() as int));
        assert(k.len() != t.mixed.len());
    }
}

/// So does a new ENCRYPT under the present key keep all apart.
pub proof fn encrypt_inv(c: Setup, s: State, plain: Bytes)
    requires handshake_inv(s), s.n < maxnonce(),
    ensures handshake_inv(encrypt_and_hash(c, s, plain)), s.sealed.is_prefix_of(encrypt_and_hash(c, s, plain).sealed),
{
    let t = encrypt_and_hash(c, s, plain);
    if keyed(s) {
        let x = next_seal(c, s, plain);
        assert(s.sealed =~= t.sealed.subrange(0, s.sealed.len() as int));
        assert forall|i: int| 0 <= i < t.sealed.len() implies handshake_seal(t, #[trigger] t.sealed[i]) by {
            if i < s.sealed.len() { assert(handshake_seal(s, s.sealed[i])); } else { assert(s.mixed =~= s.mixed.subrange(0, s.mixed.len() as int)); }
        }
        assert forall|i: int, j: int| 0 <= i < j < t.sealed.len() implies apart(t.sealed, i, j) by {
            assert(handshake_seal(s, s.sealed[i]));
            if j < s.sealed.len() { assert(apart(s.sealed, i, j)); }
        }
    } else {
        assert(s.sealed =~= t.sealed.subrange(0, s.sealed.len() as int));
    }
}

proof fn same_seals(s: State, t: State)
    requires handshake_inv(s), t.sealed == s.sealed, t.mixed == s.mixed, t.n >= s.n,
    ensures handshake_inv(t),
{
    assert forall|i: int| 0 <= i < t.sealed.len() implies handshake_seal(t, #[trigger] t.sealed[i]) by { assert(handshake_seal(s, s.sealed[i])); }
}

/// The tokens written so far, and one more.
pub proof fn write_step(c: Setup, s: State, w: Walk, done: Seq<Token>, t: Token, e: Pair)
    requires walking(c, s, w.s, done), t is S ==> !includes(done, S), s.n < 100,
    ensures walking(c, s, write_token(c, w, t, e).s, done.push(t)),
{
    let p = passed(w.s, t);
    let r = write_token(c, w, t, e).s;
    includes_push(done, t);
    assert(s.trail + done.push(t) =~= (s.trail + done).push(t));
    same_seals(w.s, p);
    match t {
        Token::E => {
            let a = mix_hash(State { e: Some(e), ..p }, e.public);
            same_seals(p, a);
            if c.pattern.psk { mixed_inv(a, r, Mix::Key(e.public)); }
        },
        Token::S => { encrypt_inv(c, p, c.s.unwrap().public); },
        Token::Psk(i) => { mixed_inv(p, r, Mix::KeyAndHash(p.psks[i as int].unwrap())); },
        _ => { mixed_inv(p, r, Mix::Key(dh_output(c, p, t).unwrap())); },
    }
}

pub proof fn read_step(c: Setup, s: State, w: Walk, done: Seq<Token>, t: Token)
    requires walking(c, s, w.s, done), t is S ==> !includes(done, S), s.n < 100,
    ensures walking(c, s, read_token(c, w, t).s, done.push(t)),
{
    let p = passed(w.s, t);
    let r = read_token(c, w, t).s;
    includes_push(done, t);
    assert(s.trail + done.push(t) =~= (s.trail + done).push(t));
    same_seals(w.s, p);
    match t {
        Token::E => {
            let re = w.text.take(c.suite.dh.publen as int);
            let a = mix_hash(State { re: Some(re), ..p }, re);
            same_seals(p, a);
            if c.pattern.psk { mixed_inv(a, r, Mix::Key(re)); }
        },
        Token::S => { same_seals(p, r); },
        Token::Psk(i) => { mixed_inv(p, r, Mix::KeyAndHash(p.psks[i as int].unwrap())); },
        _ => { mixed_inv(p, r, Mix::Key(dh_output(c, p, t).unwrap())); },
    }
}

proof fn walk_start(c: Setup, s: State)
    requires handshake_inv(s),
    ensures walking(c, s, s, Seq::empty()),
{
    assert(s.trail + Seq::<Token>::empty() =~= s.trail);
    assert(s.sealed =~= s.sealed.subrange(0, s.sealed.len() as int));
}

pub proof fn no_second_s(ts: Seq<Token>, k: int)
    requires message_shaped(ts), 0 <= k < ts.len(), ts[k] is S,
    ensures !includes(ts.take(k), S),
{
    if includes(ts.take(k), S) {
        let j = choose|j: int| 0 <= j < ts.take(k).len() && #[trigger] ts.take(k)[j] == S;
        assert(ts[j] is S);
    }
}

pub proof fn write_walking(c: Setup, s: State, ts: Seq<Token>, e: Pair, k: int)
    requires handshake_inv(s), message_shaped(ts), s.n < 100, 0 <= k <= ts.len(),
    ensures walking(c, s, write_tokens(c, Walk { s, text: Seq::empty() }, ts.take(k), e).s, ts.take(k)),
    decreases k,
{
    let w0 = Walk { s, text: Seq::empty() };
    if k == 0 { walk_start(c, s); assert(ts.take(0) =~= Seq::empty()); } else {
        write_walking(c, s, ts, e, k - 1);
        assert(ts.take(k).drop_last() =~= ts.take(k - 1));
        assert(ts.take(k) =~= ts.take(k - 1).push(ts[k - 1]));
        if ts[k - 1] is S { no_second_s(ts, k - 1); }
        write_step(c, s, write_tokens(c, w0, ts.take(k - 1), e), ts.take(k - 1), ts[k - 1], e);
    }
}

pub proof fn read_walking(c: Setup, s: State, message: Bytes, ts: Seq<Token>, k: int)
    requires handshake_inv(s), message_shaped(ts), s.n < 100, 0 <= k <= ts.len(),
    ensures walking(c, s, read_tokens(c, Walk { s, text: message }, ts.take(k)).s, ts.take(k)),
    decreases k,
{
    let w0 = Walk { s, text: message };
    if k == 0 { walk_start(c, s); assert(ts.take(0) =~= Seq::empty()); } else {
        read_walking(c, s, message, ts, k - 1);
        assert(ts.take(k).drop_last() =~= ts.take(k - 1));
        assert(ts.take(k) =~= ts.take(k - 1).push(ts[k - 1]));
        if ts[k - 1] is S { no_second_s(ts, k - 1); }
        read_step(c, s, read_tokens(c, w0, ts.take(k - 1)), ts.take(k - 1), ts[k - 1]);
    }
}

/// An "e" that was passed has given the party its ephemeral key, and nothing else has.
pub proof fn write_e(c: Setup, w: Walk, ts: Seq<Token>, e: Pair, k: int)
    requires 0 <= k <= ts.len(),
    ensures write_tokens(c, w, ts.take(k), e).s.e == if includes(ts.take(k), E) { Some(e) } else { w.s.e },
    decreases k,
{
    if k > 0 {
        assert(ts.take(k).drop_last() =~= ts.take(k - 1));
        assert(ts.take(k) =~= ts.take(k - 1).push(ts[k - 1]));
        includes_push(ts.take(k - 1), ts[k - 1]);
        write_e(c, w, ts, e, k - 1);
    }
}

pub proof fn read_e(c: Setup, w: Walk, ts: Seq<Token>)
    ensures read_tokens(c, w, ts).s.e == w.s.e,
    decreases ts.len(),
{
    if ts.len() > 0 { read_e(c, w, ts.drop_last()); }
}

proof fn flat_push(ms: Seq<Seq<Token>>, i: int)
    requires 0 <= i < ms.len(),
    ensures flat(ms.take(i + 1)) == flat(ms.take(i)) + ms[i],
{
    assert(ms.take(i + 1).drop_last() =~= ms.take(i));
}

/// The message is over: its last ENCRYPT or DECRYPT, and Split() if it was the last.
proof fn message_holds(c: Setup, s: State, w: State, a: State)
    requires
        holds(c, s), shaped(c.pattern), s.phase is Handshake, !finished(c, s), walking(c, s, w, present(c, s)),
        handshake_inv(a), a.n <= w.n + 1,
        a.trail == w.trail, a.pos == w.pos, a.phase == w.phase, a.psks == w.psks, a.e == w.e,
        a.installed == w.installed, a.given == w.given, a.careless == w.careless,
        ephemeral_there(c, message_done(c, a)),
    ensures holds(c, message_done(c, a)),
{
    let t = message_done(c, a);
    flat_push(c.pattern.messages, s.pos as int);
    same_seals(a, t);
}

/// The end of a message with regard to the ephemeral key: the party's first message sends it.
proof fn own_e(c: Setup, s: State, a: State)
    requires
        holds(c, s), shaped(c.pattern), s.phase is Handshake, !finished(c, s), a.pos == s.pos,
        a.e is Some <==> s.e is Some || my_turn(c, s) && includes(present(c, s), E),
    ensures ephemeral_there(c, message_done(c, a)),
{
}

proof fn written_holds(c: Setup, s: State, payload: Bytes, d: Draw)
    requires holds(c, s), shaped(c.pattern), s.phase is Handshake, !finished(c, s), my_turn(c, s),
    ensures holds(c, after_write(c, s, payload, d)), s.sealed.is_prefix_of(after_write(c, s, payload, d).sealed),
{
    hide(in_order);
    hide(ephemeral_there);
    let ts = present(c, s);
    let e = ephemeral(c, d);
    let w = write_walk(c, s, d);
    assert(ts.take(ts.len() as int) =~= ts);
    write_walking(c, s, ts, e, ts.len() as int);
    encrypt_inv(c, w.s, payload);
    let a = encrypt_and_hash(c, w.s, payload);
    assert(s.sealed.is_prefix_of(a.sealed));
    assert(holds(c, message_done(c, a))) by {
        write_e(c, Walk { s, text: Seq::empty() }, ts, e, ts.len() as int);
        own_e(c, s, a);
        message_holds(c, s, w.s, a);
    }
}

proof fn read_holds(c: Setup, s: State, message: Bytes)
    requires holds(c, s), shaped(c.pattern), s.phase is Handshake, !finished(c, s), !my_turn(c, s),
    ensures holds(c, after_read(c, s, message)), after_read(c, s, message).sealed == s.sealed,
{
    hide(in_order);
    hide(ephemeral_there);
    let ts = present(c, s);
    let w = read_walk(c, s, message);
    assert(ts.take(ts.len() as int) =~= ts);
    read_walking(c, s, message, ts, ts.len() as int);
    read_seals_nothing(c, Walk { s, text: message }, ts);
    read_e(c, Walk { s, text: message }, ts);
    let a = decrypt_and_hash(w.s, w.text);
    same_seals(w.s, a);
    own_e(c, s, a);
    message_holds(c, s, w.s, a);
}

proof fn read_seals_nothing(c: Setup, w: Walk, ts: Seq<Token>)
    ensures read_tokens(c, w, ts).s.sealed == w.s.sealed,
    decreases ts.len(),
{
    if ts.len() > 0 { read_seals_nothing(c, w, ts.drop_last()); }
}

// ---- after the handshake ----

proof fn into_holds(c: Setup, s: State, t: State)
    requires holds(c, s), s.phase is Handshake, finished(c, s), t == (State { phase: t.phase, ..s }), t.phase is Transport || t.phase is Stateless,
    ensures holds(c, t),
{
    assert forall|i: int| 0 <= i < t.sealed.len() implies transport_seal_ok(c, t, #[trigger] t.sealed[i]) by {
        assert(handshake_seal(s, s.sealed[i]));
        assert(root(t.sealed[i].key) is Handshake);
    }
    assert(no_reuse(t));
}

proof fn rekeyed_roots(k: Key)
    ensures root(Key::Rekeyed(Box::new(k))) == root(k), depth(Key::Rekeyed(Box::new(k))) == depth(k) + 1,
{
}

proof fn sent_holds(c: Setup, s: State, nonce: Option<nat>, ad: Bytes, payload: Bytes)
    requires holds(c, s), nonce is Some ==> s.phase is Stateless, nonce is None ==> s.phase is Transport, nonce_of(sending(c, s), nonce) < maxnonce(),
    ensures holds(c, after_send(c, s, nonce, ad, payload)),
{
    let t = after_send(c, s, nonce, ad, payload);
    let x = transport_seal(c, s, nonce, ad, payload);
    let n = s.sealed.len() as int;
    assert(t.sealed[n] == x);
    if let Some(k) = nonce { assert(t.given[s.given.len() as int] == k); }
    assert forall|i: int| 0 <= i < t.sealed.len() implies transport_seal_ok(c, t, #[trigger] t.sealed[i]) by {
        if i < n {
            assert(transport_seal_ok(c, s, s.sealed[i]));
            if s.given.contains(s.sealed[i].nonce) { let j = s.given.index_of(s.sealed[i].nonce); assert(t.given[j] == s.sealed[i].nonce) by { if nonce is Some { assert(t.given[j] == s.given[j]); } } }
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < t.sealed.len() && !t.careless implies apart(t.sealed, i, j) by {
        assert(transport_seal_ok(c, s, s.sealed[i]));
        if j < n { assert(apart(s.sealed, i, j)); }
    }
    if !(s.phase is Stateless) {
        assert forall|i: int, j: int| 0 <= i < j < t.sealed.len() && #[trigger] t.sealed[i].key == #[trigger] t.sealed[j].key && t.sealed[i].nonce == t.sealed[j].nonce
            implies t.sealed[i].nonce == maxnonce() by {
            assert(transport_seal_ok(c, s, s.sealed[i]));
            if j < n { assert(s.sealed[i].key == s.sealed[j].key); } else { assert(!(x.key is Handshake)); }
        }
    }
}

/// Rekey() of one direction: its key was not used with the reserved nonce before, and the new key not at all.
proof fn rekeyed_holds(c: Setup, s: State, out: bool)
    requires holds(c, s), s.phase is Stateless || s.phase is Transport,
    ensures holds(c, if out { after_rekey_sending(c, s) } else { after_rekey_receiving(c, s) }),
{
    let t = if out { after_rekey_sending(c, s) } else { after_rekey_receiving(c, s) };
    let old = if out { sending(c, s).key } else { receiving(c, s).key };
    let x = rekey_seal(old);
    let n = s.sealed.len() as int;
    assert(t.sealed[n] == x);
    rekeyed_roots(old);
    assert forall|i: int| 0 <= i < t.sealed.len() implies transport_seal_ok(c, t, #[trigger] t.sealed[i]) by {
        if i < n { assert(transport_seal_ok(c, s, s.sealed[i])); }
    }
    assert forall|i: int, j: int| 0 <= i < j < t.sealed.len() && !t.careless implies apart(t.sealed, i, j) by {
        assert(transport_seal_ok(c, s, s.sealed[i]));
        if j < n { assert(apart(s.sealed, i, j)); }
    }
    if !(s.phase is Stateless) {
        assert forall|i: int, j: int| 0 <= i < j < t.sealed.len() && #[trigger] t.sealed[i].key == #[trigger] t.sealed[j].key && t.sealed[i].nonce == t.sealed[j].nonce
            implies t.sealed[i].nonce == maxnonce() by {
            if j < n { assert(s.sealed[i].key == s.sealed[j].key); }
        }
    }
}

proof fn contains_push(v: Seq<Bytes>, k: Bytes)
    ensures v.push(k).contains(k), forall|b: Bytes| #[trigger] v.contains(b) ==> v.push(k).contains(b),
{
    assert(v.push(k)[v.len() as int] == k);
    assert forall|b: Bytes| #[trigger] v.contains(b) implies v.push(k).contains(b) by { assert(v.push(k)[v.index_of(b)] == b); }
}

proof fn installed_holds(c: Setup, s: State, way: Way, k: Bytes)
    requires holds(c, s), s.phase is Stateless || s.phase is Transport,
    ensures holds(c, installed(c, s, way, k)),
{
    let t = installed(c, s, way, k);
    contains_push(s.installed, k);
    assert forall|i: int| 0 <= i < t.sealed.len() implies transport_seal_ok(c, t, #[trigger] t.sealed[i]) by {
        assert(transport_seal_ok(c, s, s.sealed[i]));
    }
    assert(no_reuse(t) == no_reuse(s));
}

/// One step keeps the invariant.
pub proof fn holds_step(c: Setup, s: State, e: Event)
    requires holds(c, s), standard(c), can(c, s, e),
    ensures holds(c, advance(c, s, e)), s.sealed.is_prefix_of(advance(c, s, e).sealed),
{
    standard_shaped(c);
    let t = advance(c, s, e);
    assert(s.sealed =~= s.sealed.subrange(0, s.sealed.len() as int));
    if e.answer is Refused { return; }
    match e.call {
        Call::Start => {
            assert(c.pattern.messages.take(0) =~= Seq::empty());
        },
        Call::Write { payload, room } => {
            assert(!reason(c, s, e, Refusal::NotTurnToWrite) && !reason(c, s, e, Refusal::HandshakeAlreadyFinished));
            written_holds(c, s, payload, e.draw);
        },
        Call::Read { message, room } => {
            assert(!reason(c, s, e, Refusal::NotTurnToRead) && !reason(c, s, e, Refusal::HandshakeAlreadyFinished));
            read_holds(c, s, message);
        },
        Call::SetPsk { at, psk } => { same_seals(s, t); },
        Call::IntoTransport | Call::IntoStateless => {
            assert(!reason(c, s, e, Refusal::HandshakeNotFinished));
            into_holds(c, s, t);
        },
        Call::Send { nonce, ad, payload, room } => {
            assert(!reason(c, s, e, Refusal::OneWay) && !reason(c, s, e, Refusal::Exhausted));
            sent_holds(c, s, nonce, ad, payload);
            assert(s.sealed =~= t.sealed.subrange(0, s.sealed.len() as int));
        },
        Call::Receive { nonce, ad, message, room } => {
            assert forall|i: int| 0 <= i < t.sealed.len() implies transport_seal_ok(c, t, #[trigger] t.sealed[i]) by { assert(transport_seal_ok(c, s, s.sealed[i])); }
        },
        Call::RekeySending => { rekeyed_holds(c, s, true); assert(s.sealed =~= t.sealed.subrange(0, s.sealed.len() as int)); },
        Call::RekeyReceiving => { rekeyed_holds(c, s, false); assert(s.sealed =~= t.sealed.subrange(0, s.sealed.len() as int)); },
        Call::Install { way, key } => { installed_holds(c, s, way, key); },
        Call::SetReceivingNonce(n) => {
            assert forall|i: int| 0 <= i < t.sealed.len() implies transport_seal_ok(c, t, #[trigger] t.sealed[i]) by { assert(transport_seal_ok(c, s, s.sealed[i])); }
        },
    }
}

pub proof fn holds_start(c: Setup)
    ensures holds(c, initial()),
{
    assert(c.pattern.messages.take(0) =~= Seq::empty());
}

/// What `holds` says of the clauses.
pub proof fn holds_safe(c: Setup, s: State)
    requires holds(c, s),
    ensures in_order(c, s), !s.careless ==> no_reuse(s), !(s.phase is Stateless) ==> counted_apart(s), reserved_kept(s),
{
    if s.phase is Transport || s.phase is Stateless {
        assert forall|i: int| 0 <= i < s.sealed.len() && (#[trigger] s.sealed[i]).nonce >= maxnonce() implies s.sealed[i] == rekey_seal(s.sealed[i].key) by {
            assert(transport_seal_ok(c, s, s.sealed[i]));
        }
    } else if !(s.phase is New) {
        assert forall|i: int| 0 <= i < s.sealed.len() implies (#[trigger] s.sealed[i]).nonce < maxnonce() by { assert(handshake_seal(s, s.sealed[i])); }
    }
}

/// The clauses hold in every state of every run.
pub proof fn theorem_noise_safe(c: Setup, tr: Seq<State>)
    requires standard(c), is_behavior::<P>(tr, c),
    ensures forall|i: int| 0 <= i < tr.len() ==> {
        &&& in_order(c, #[trigger] tr[i])
        &&& !tr[i].careless ==> no_reuse(tr[i])
        &&& !(tr[i].phase is Stateless) ==> counted_apart(tr[i])
        &&& reserved_kept(tr[i])
    },
{
    assert forall|i: int| 0 <= i < tr.len() implies holds(c, #[trigger] tr[i]) by { every_state(c, tr, i); }
    assert forall|i: int| 0 <= i < tr.len() implies {
        &&& in_order(c, #[trigger] tr[i])
        &&& !tr[i].careless ==> no_reuse(tr[i])
        &&& !(tr[i].phase is Stateless) ==> counted_apart(tr[i])
        &&& reserved_kept(tr[i])
    } by { holds_safe(c, tr[i]); }
}

proof fn every_state(c: Setup, tr: Seq<State>, i: int)
    requires standard(c), is_behavior::<P>(tr, c), 0 <= i < tr.len(),
    ensures holds(c, tr[i]),
    decreases i,
{
    use crate::protocol::ghost_log_core::LogProtocol;
    if i == 0 { holds_start(c); } else {
        every_state(c, tr, i - 1);
        assert(P::next(tr[i - 1], tr[i - 1 + 1], c));
        let e = choose|e: Event| can(c, tr[i - 1], e) && tr[i] == #[trigger] advance(c, tr[i - 1], e);
        holds_step(c, tr[i - 1], e);
    }
}

} // verus!
