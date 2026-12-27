//! Proof only: how the calls after the handshake are recorded.
use vstd::prelude::*;
use super::cipherstate::roomy;
use super::journal::{seals_of, At, Journal};
use crate::protocol::Noise::crypto::{maxmsglen, maxnonce, Bytes};
use crate::protocol::Noise::safety::*;
use crate::protocol::Noise::schedule::*;
use crate::protocol::Noise::session::*;

verus! {

pub open spec fn call(call: Call, answer: Answer) -> Event { Event { call, draw: Draw::Not, answer } }

/// A message that is sent.
pub open spec fn send_event(c: Setup, s: State, nonce: Option<nat>, ad: Bytes, payload: Bytes, room: nat) -> Event {
    call(Call::Send { nonce, ad, payload, room }, Answer::Octets(ciphertext(c.suite, c.name, transport_seal(c, s, nonce, ad, payload))))
}

/// What a message that is received leaves in the buffer: what the host's `decrypt` leaves, with the key of the direction and the nonce.
pub open spec fn left_of_received(c: Setup, s: State, nonce: Option<nat>, ad: Bytes, message: Bytes, before: Bytes) -> Bytes {
    let x = receiving(c, s);
    (c.suite.cipher.left)(key_octets(c.suite, c.name, x.key), nonce_of(x, nonce), ad, message, before)
}

/// The message is given to the cipher: the party may receive, the message is not too long, the nonce is not the reserved one, and the
/// payload would have room.
pub open spec fn receive_due(c: Setup, s: State, nonce: Option<nat>, message: Bytes, before: Bytes) -> bool {
    !(c.pattern.oneway && c.initiator) && message.len() <= maxmsglen() && nonce_of(receiving(c, s), nonce) < maxnonce() && roomy(message, before)
}

/// The phase in which messages have the nonce of the application, or the other one.
pub open spec fn phase_of(s: State, nonce: Option<nat>) -> bool { if nonce is Some { s.phase is Stateless } else { s.phase is Transport } }

pub open spec fn send_place(j0: Journal, nonce: Option<nat>, ad: Bytes, payload: Bytes, room: nat) -> At {
    At { old: j0, e: send_event(j0.setup(), j0.state(), nonce, ad, payload, room), made: seq![] }
}

/// A message is about to be encrypted: nothing can go wrong any more, and the call is recorded.
pub proof fn send_begins(tracked j: &mut Journal, nonce: Option<nat>, ad: Bytes, payload: Bytes, room: nat)
    requires
        old(j).inv(), phase_of(old(j).state(), nonce), old(j).state().channels is Some,
        forall|x: Refusal| !#[trigger] no_send(old(j).setup(), old(j).state(), nonce, payload, room, x),
    ensures
        j.setup() == old(j).setup(),
        send_place(*old(j), nonce, ad, payload, room).next(*j, transport_seal(old(j).setup(), old(j).state(), nonce, ad, payload)),
{
    reveal(seals_of);
    let c = j.setup();
    let s = j.state();
    let ev = send_event(c, s, nonce, ad, payload, room);
    let x = transport_seal(c, s, nonce, ad, payload);
    assert forall|r: Refusal| !reason(c, s, ev, r) by { assert(!no_send(c, s, nonce, payload, room, r)); }
    assert(seals_of(c, s, ev) =~= seq![x]);
    assert(Seq::<Seal>::empty().push(x) =~= seq![x]);
    assert(seq![x] =~= seq![x].subrange(0, 1));
    j.begin(ev);
    j.begun(*old(j), ev, seq![]);
}

/// It is encrypted, and the application has it.
pub proof fn send_ends(tracked j: &mut Journal, j0: Journal, nonce: Option<nat>, ad: Bytes, payload: Bytes, room: nat)
    requires
        send_place(j0, nonce, ad, payload, room).then(*old(j), transport_seal(j0.setup(), j0.state(), nonce, ad, payload)),
        phase_of(j0.state(), nonce), j0.state().channels is Some, standard(j0.setup()), holds(j0.setup(), j0.state()),
        forall|x: Refusal| !#[trigger] no_send(j0.setup(), j0.state(), nonce, payload, room, x),
    ensures
        j.did(j0, send_event(j0.setup(), j0.state(), nonce, ad, payload, room)), holds(j.setup(), j.state()),
        j.state() == after_send(j0.setup(), j0.state(), nonce, ad, payload),
{
    reveal(seals_of);
    let c = j0.setup();
    let s = j0.state();
    let ev = send_event(c, s, nonce, ad, payload, room);
    let x = transport_seal(c, s, nonce, ad, payload);
    assert forall|r: Refusal| !reason(c, s, ev, r) by { assert(!no_send(c, s, nonce, payload, room, r)); }
    assert(seals_of(c, s, ev) =~= Seq::<Seal>::empty().push(x));
    j.answer(j0, ev);
    holds_step(c, s, ev);
}

/// The key of one direction, and the call that replaces it by REKEY.
pub open spec fn rekey_call(out: bool) -> Event { call(if out { Call::RekeySending } else { Call::RekeyReceiving }, Answer::Done) }

pub open spec fn key_of(c: Setup, s: State, out: bool) -> Key { if out { sending(c, s).key } else { receiving(c, s).key } }

pub open spec fn after_rekey(c: Setup, s: State, out: bool) -> State { if out { after_rekey_sending(c, s) } else { after_rekey_receiving(c, s) } }

pub proof fn rekey_begins(tracked j: &mut Journal, out: bool)
    requires old(j).inv(), old(j).state().phase is Transport || old(j).state().phase is Stateless, old(j).state().channels is Some,
    ensures
        j.setup() == old(j).setup(),
        (At { old: *old(j), e: rekey_call(out), made: seq![] }).next(*j, rekey_seal(key_of(old(j).setup(), old(j).state(), out))),
{
    reveal(seals_of);
    let c = j.setup();
    let s = j.state();
    let ev = rekey_call(out);
    let x = rekey_seal(key_of(c, s, out));
    assert(seals_of(c, s, ev) =~= seq![x]);
    assert(Seq::<Seal>::empty().push(x) =~= seq![x]);
    assert(seq![x] =~= seq![x].subrange(0, 1));
    j.begin(ev);
    j.begun(*old(j), ev, seq![]);
}

pub proof fn rekey_ends(tracked j: &mut Journal, j0: Journal, out: bool)
    requires
        (At { old: j0, e: rekey_call(out), made: seq![] }).then(*old(j), rekey_seal(key_of(j0.setup(), j0.state(), out))),
        j0.state().phase is Transport || j0.state().phase is Stateless, j0.state().channels is Some, standard(j0.setup()), holds(j0.setup(), j0.state()),
    ensures j.did(j0, rekey_call(out)), holds(j.setup(), j.state()), j.state() == after_rekey(j0.setup(), j0.state(), out),
{
    reveal(seals_of);
    let c = j0.setup();
    let s = j0.state();
    let ev = rekey_call(out);
    assert(seals_of(c, s, ev) =~= Seq::<Seal>::empty().push(rekey_seal(key_of(c, s, out))));
    j.answer(j0, ev);
    holds_step(c, s, ev);
}

/// A call that encrypts nothing and is not refused, or is.
pub proof fn plain(tracked j: &mut Journal, e: Event)
    requires
        old(j).inv(), can(old(j).setup(), old(j).state(), e), e.draw is Not, standard(old(j).setup()), holds(old(j).setup(), old(j).state()),
        !(e.call is Send) || e.answer is Refused, !(e.call is RekeySending) && !(e.call is RekeyReceiving) && !(e.call is Write) && !(e.call is Start) && !(e.call is Read),
    ensures j.did(*old(j), e), holds(j.setup(), j.state()), j.setup() == old(j).setup(), j.state() == advance(old(j).setup(), old(j).state(), e),
{
    let c = j.setup();
    let s = j.state();
    j.whole(e);
    holds_step(c, s, e);
}

/// The application's keys: the call for each, the initiator's direction first.
pub open spec fn install(way: Way, key: Bytes) -> Event { call(Call::Install { way, key }, Answer::Done) }

pub open spec fn installs(j: Journal, j0: Journal, initiator: Option<Bytes>, responder: Option<Bytes>) -> bool {
    match (initiator, responder) {
        (None, None) => j == j0,
        (Some(a), None) => j.did(j0, install(Way::ToResponder, a)),
        (None, Some(b)) => j.did(j0, install(Way::ToInitiator, b)),
        (Some(a), Some(b)) => exists|m: Journal| #[trigger] m.did(j0, install(Way::ToResponder, a)) && j.did(m, install(Way::ToInitiator, b)),
    }
}

} // verus!
