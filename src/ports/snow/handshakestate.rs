//! snow/src/handshakestate.rs.
use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;
use vstd::utf8::encode_utf8;
use super::cipherstate::{cipher_of, left_by_decrypt, rekeyed, roomy, CipherState, CipherStates};
use super::constants::{MAXDHLEN, MAXMSGLEN, PSKLEN, TAGLEN};
use super::error::{refusal, Error, InitStage, StateProblem};
use super::journal::{self, seals_of, At, Journal};
use super::params::patterns::{has_psk, messages, modified, token, tokens, with_psk_flag, written_out};
use super::params::{DhToken, HandshakeTokens, MessagePatterns, NoiseParams, Token};
use super::stateless_transportstate::StatelessTransportState;
use super::symmetricstate::{last_hashed, last_input, last_split, left_of_text, SymmetricState, SymmetricStateCheckpoint};
use super::transport_proof::call;
use super::transportstate::TransportState;
use super::types::{cipher_ok, dh_ok, hash_ok, spent, suite_ok, Dh, Hash, Random};
use super::utils::{clean, rest_kept, Toggle};
use super::read_proof::{read_refusal, static_read, Reading};
use super::write_proof::{rest_checked, Writing};
use crate::protocol::Noise::crypto::{maxmsglen, taglen, Bytes, Pair, Suite};
use crate::protocol::Noise::pattern as noise;
use crate::protocol::Noise::safety::*;
use crate::protocol::Noise::schedule::*;
use crate::protocol::Noise::session::{self, *};
use crate::protocol::Noise::walks::*;

verus! {

/// A state machine encompassing the handshake phase of a Noise session.
///
/// **Note:** you are probably looking for [`Builder`](struct.Builder.html) to
/// get started.
///
/// See: <https://noiseprotocol.org/noise.html#the-handshakestate-object>
pub struct HandshakeState {
    pub rng: Box<dyn Random>,
    pub symmetricstate: SymmetricState,
    pub cipherstates: CipherStates,
    pub s: Toggle<Box<dyn Dh>>,
    pub e: Toggle<Box<dyn Dh>>,
    pub fixed_ephemeral: bool,
    pub rs: Toggle<[u8; MAXDHLEN]>,
    pub re: Toggle<[u8; MAXDHLEN]>,
    pub initiator: bool,
    pub params: NoiseParams,
    pub psks: [Option<[u8; PSKLEN]>; 10],
    pub my_turn: bool,
    pub message_patterns: MessagePatterns,
    pub pattern_position: usize,
}

pub struct HandshakeCheckpoint {
    pub rs: Toggle<[u8; MAXDHLEN]>, // [port, T5]
    pub re: Toggle<[u8; MAXDHLEN]>, // [port, T5]
    pub symmetric_state: SymmetricStateCheckpoint, // [port, T5]
}

// ---- how the code stands to the model ----

/// The setups a session can have here.
pub open spec fn setup_ok(c: Setup) -> bool {
    &&& suite_ok(c.suite) && standard(c)
    &&& c.s matches Some(p) ==> p.public == (c.suite.dh.public)(p.private)
    &&& c.fixed_e matches Some(p) ==> p.public == (c.suite.dh.public)(p.private)
}

/// The other party's key: the first DHLEN octets, when it is known. There is nothing else in the array.
pub open spec fn knows(t: Toggle<[u8; MAXDHLEN]>, k: Option<Bytes>, n: nat) -> bool {
    t.on == (k is Some) && (k matches Some(b) ==> b == t.inner@.take(n as int)) && clean(t.inner@, if k is Some { n as int } else { 0 })
}

pub open spec fn psks_of(v: Seq<Option<[u8; PSKLEN]>>) -> Seq<Option<Bytes>> {
    Seq::new(v.len(), |i: int| match v[i] { Some(k) => Some(k@), None => None })
}

/// The buffer after a call, and its result, are this answer.
pub open spec fn answers(r: Result<usize, Error>, out: Bytes, a: Answer) -> bool {
    match r {
        Ok(n) => n <= out.len() && a == Answer::Octets(out.take(n as int)),
        Err(e) => refusal(e) is Some && a == Answer::Refused(refusal(e).unwrap()),
    }
}

/// What a call that reads leaves in the buffer: `left`, which is what the decryption of the payload leaves there. That is the payload, and
/// behind it no more than the 16 octets that a tag has; after a `Decrypt` error, no more than the message is long. If it is refused
/// before that, the buffer is as it was. `due`: nothing but the payload itself speaks against the message.
pub open spec fn left_by_read(r: Result<usize, Error>, message: Bytes, out: Bytes, before: Bytes, left: Bytes, due: bool) -> bool {
    &&& left_by_decrypt(r, out, before, left, due)
    &&& match r { Ok(n) => rest_kept(out, before, n + 16), Err(_) => rest_kept(out, before, message.len() as int) }
}

/// The payload of a handshake message, decrypted or in clear.
pub open spec fn left_of_message(c: Setup, s: State, message: Bytes, before: Bytes) -> Bytes {
    let w = read_tokens(c, Walk { s, text: message }, present(c, s));
    left_of_text(c, w.s, w.text, before)
}

/// The payload of a handshake message is given to the cipher: there is a message to read, its tokens were read and nothing was wrong
/// with them, there is a key, and the payload would have room.
#[verifier::opaque]
pub open spec fn payload_due(c: Setup, s: State, message: Bytes, before: Bytes) -> bool {
    let w = read_tokens(c, Walk { s, text: message }, present(c, s));
    &&& !my_turn(c, s) && !finished(c, s) && message.len() <= maxmsglen() && read_fault(c, Walk { s, text: message }, present(c, s)) is None
    &&& keyed(w.s) && roomy(w.text, before)
}

/// The last of the first `k` tokens.
pub open spec fn last_of(ts: Seq<noise::Token>, k: int) -> Option<noise::Token> { if k > 0 { Some(ts[k - 1]) } else { None } }

// ---- what a message leaves in the parts of the object that snow's checkpoint does not have ----

impl HandshakeState {
    /// Inside a message that has come to `s`, by the token `t` if there was one. `old` is the object before it.
    #[verifier::opaque]
    pub open spec fn busy(self, old: HandshakeState, c: Setup, s: State, t: Option<noise::Token>) -> bool {
        self.symmetricstate.worked(old.symmetricstate, c, s, t) && (s.e is None ==> self.e == old.e)
    }

    /// After a message that was written or read, from the state `s0` to `n`: the hash object has the last input of the message or of
    /// Split(), or nothing. Without a key the cipher of the handshake is the one that it was, and without a new ephemeral key so is that
    /// key pair.
    #[verifier::opaque]
    pub open spec fn settled(self, old: HandshakeState, c: Setup, s0: State, n: State) -> bool {
        &&& spent(self.symmetricstate.hasher.data(), if n.channels is Some { last_split(c, n) } else { last_hashed(c, n) })
        &&& !keyed(n) ==> self.symmetricstate.cipherstate == old.symmetricstate.cipherstate
        &&& n.e == s0.e ==> self.e == old.e
    }

    /// After a message that was refused when it had come to `s`: the same for its last token. A key that it made, or its ephemeral key, is
    /// still there if there was none before; a generator that failed left the key pair alone.
    pub open spec fn stopped(self, old: HandshakeState, c: Setup, s0: State, s: State, t: Option<noise::Token>, d: Draw) -> bool {
        let x = self.symmetricstate;
        &&& match t { Some(t) => spent(x.hasher.data(), last_input(c, s, t)), None => x.hasher == old.symmetricstate.hasher }
        &&& !keyed(s0) ==> if keyed(s) { x.cipherstate.holds(c, Key::Handshake(s.mixed), s.n) } else { x.cipherstate == old.symmetricstate.cipherstate }
        &&& match s.e {
            Some(p) => self.e.on && self.e.inner.pair() == p,
            None => if d is Failed { self.e.on == old.e.on && self.e.inner.pair() == old.e.inner.pair() } else { self.e == old.e },
        }
    }

    /// The message stopped after some of its tokens, and nothing spoke against these. Out of turn there are none.
    #[verifier::opaque]
    pub open spec fn stopped_writing(self, old: HandshakeState, c: Setup, s: State, d: Draw) -> bool {
        let w = Walk { s, text: Seq::empty() };
        exists|k: int| 0 <= k <= present(c, s).len() && (k == 0 || my_turn(c, s) && !finished(c, s) && write_fault(c, w, present(c, s).take(k), ephemeral(c, d)) is None)
            && self.stopped(old, c, s, (#[trigger] write_tokens(c, w, present(c, s).take(k), ephemeral(c, d))).s, last_of(present(c, s), k), d)
    }

    #[verifier::opaque]
    pub open spec fn stopped_reading(self, old: HandshakeState, c: Setup, s: State, message: Bytes) -> bool {
        let w = Walk { s, text: message };
        exists|k: int| 0 <= k <= present(c, s).len() && (k == 0 || !my_turn(c, s) && !finished(c, s) && message.len() <= maxmsglen() && read_fault(c, w, present(c, s).take(k)) is None)
            && self.stopped(old, c, s, (#[trigger] read_tokens(c, w, present(c, s).take(k))).s, last_of(present(c, s), k), Draw::Not)
    }

    /// One token more: `n` is the state after it.
    proof fn busied(self, from: HandshakeState, old: HandshakeState, c: Setup, s: State, n: State, before: Option<noise::Token>, t: noise::Token)
        requires
            from.busy(old, c, s, before), spent(self.symmetricstate.hasher.data(), last_input(c, n, t)), n.e is None ==> s.e is None && self.e == from.e,
            !keyed(n) ==> !keyed(s) && self.symmetricstate.cipherstate == from.symmetricstate.cipherstate,
        ensures self.busy(old, c, n, Some(t)),
    {
        reveal(HandshakeState::busy);
    }

    /// The hash object after the payload, with which the transcript came to `x`, or after Split().
    pub open spec fn has_sealed(self, c: Setup, x: State, last: bool) -> bool { spent(self.symmetricstate.hasher.data(), if last { last_split(c, x) } else { last_hashed(c, x) }) }

    /// The payload is done too, and Split() after the last message: `x` is the state with the payload.
    proof fn settles(self, from: HandshakeState, old: HandshakeState, c: Setup, s0: State, s: State, t: Option<noise::Token>, x: State, n: State)
        requires
            from.busy(old, c, s, t), from.kept(old, s0), self.e == from.e, x.mixed == s.mixed, x.e == s.e, n == (State { pos: n.pos, channels: n.channels, ..x }),
            self.has_sealed(c, x, n.channels is Some),
            !keyed(s) ==> self.symmetricstate.cipherstate == from.symmetricstate.cipherstate,
        ensures self.settled(old, c, s0, n),
    {
        reveal(HandshakeState::settled); reveal(HandshakeState::busy); reveal(HandshakeState::kept);
    }

    /// Only these parts count.
    proof fn still_settled(self, from: HandshakeState, old: HandshakeState, c: Setup, s0: State, n: State)
        requires from.settled(old, c, s0, n), self.e == from.e, self.symmetricstate == from.symmetricstate,
        ensures self.settled(old, c, s0, n),
    {
        reveal(HandshakeState::settled);
    }

    /// A message can be refused after any of its tokens.
    proof fn stops_writing(self, old: HandshakeState, m: Writing, j: Journal, i: int, d: Draw, text: Bytes, begun: bool)
        requires self.mid(m.c(), m.at(i, d).s), self.busy(old, m.c(), m.at(i, d).s, last_of(m.ts(), i)), m.stage(j, i, d, text, begun),
        ensures self.stopped_writing(old, m.c(), m.s(), d), 0 <= i,
    {
        reveal(HandshakeState::mid); reveal(HandshakeState::busy); reveal(HandshakeState::stopped_writing); reveal(SymmetricState::stands);
        m.comes_to(j, i, d, text, begun);
        assert(self.stopped(old, m.c(), m.s(), m.at(i, d).s, last_of(m.ts(), i), d));
    }

    /// And at its "e", if the generator fails: what the host did to the key pair is all that has changed.
    proof fn stops_drawing(self, from: HandshakeState, old: HandshakeState, m: Writing, j: Journal, i: int, d: Draw, text: Bytes, begun: bool)
        requires
            from.mid(m.c(), m.at(i, d).s), from.busy(old, m.c(), m.at(i, d).s, last_of(m.ts(), i)), m.stage(j, i, d, text, begun), i < m.ts().len(), m.ts()[i] is E,
            m.s().e is None, self.symmetricstate == from.symmetricstate, self.e.on == from.e.on, self.e.inner.pair() == from.e.inner.pair(),
        ensures self.stopped_writing(old, m.c(), m.s(), Draw::Failed),
    {
        reveal(HandshakeState::mid); reveal(HandshakeState::busy); reveal(HandshakeState::stopped_writing); reveal(SymmetricState::stands);
        m.comes_to(j, i, d, text, begun);
        assert(self.stopped(old, m.c(), m.s(), m.at(i, d).s, last_of(m.ts(), i), Draw::Failed));
    }

    proof fn stops_reading(self, old: HandshakeState, m: Reading, i: int)
        requires self.mid(m.c(), m.at(i).s), self.busy(old, m.c(), m.at(i).s, last_of(m.ts(), i)), m.stage(i), m.at(i).s.e is None ==> self.e == old.e,
        ensures self.stopped_reading(old, m.c(), m.s(), m.message), 0 <= i,
    {
        reveal(HandshakeState::mid); reveal(HandshakeState::busy); reveal(HandshakeState::stopped_reading); reveal(SymmetricState::stands);
        m.comes_to(i);
        assert(self.stopped(old, m.c(), m.s(), m.at(i).s, last_of(m.ts(), i), Draw::Not));
    }

    /// Only these parts count, and the cipher only if there was no key before.
    proof fn still_stopped(self, from: HandshakeState, old: HandshakeState, c: Setup, s: State, d: Draw, message: Bytes)
        requires
            self.e == from.e, self.symmetricstate.hasher == from.symmetricstate.hasher, !keyed(s) ==> self.symmetricstate.cipherstate == from.symmetricstate.cipherstate,
        ensures
            from.stopped_writing(old, c, s, d) ==> self.stopped_writing(old, c, s, d), from.stopped_reading(old, c, s, message) ==> self.stopped_reading(old, c, s, message),
    {
        reveal(HandshakeState::stopped_writing); reveal(HandshakeState::stopped_reading);
        assert forall|n: State, t: Option<noise::Token>, x: Draw| #[trigger] from.stopped(old, c, s, n, t, x) implies self.stopped(old, c, s, n, t, x) by {}
        if from.stopped_writing(old, c, s, d) {
            let w = Walk { s, text: Seq::empty() };
            let k = choose|k: int| 0 <= k <= present(c, s).len() && (k == 0 || my_turn(c, s) && !finished(c, s) && write_fault(c, w, present(c, s).take(k), ephemeral(c, d)) is None)
                && from.stopped(old, c, s, (#[trigger] write_tokens(c, w, present(c, s).take(k), ephemeral(c, d))).s, last_of(present(c, s), k), d);
            assert(self.stopped(old, c, s, write_tokens(c, w, present(c, s).take(k), ephemeral(c, d)).s, last_of(present(c, s), k), d));
        }
        if from.stopped_reading(old, c, s, message) {
            let w = Walk { s, text: message };
            let k = choose|k: int| 0 <= k <= present(c, s).len() && (k == 0 || !my_turn(c, s) && !finished(c, s) && message.len() <= maxmsglen() && read_fault(c, w, present(c, s).take(k)) is None)
                && from.stopped(old, c, s, (#[trigger] read_tokens(c, w, present(c, s).take(k))).s, last_of(present(c, s), k), Draw::Not);
            assert(self.stopped(old, c, s, read_tokens(c, w, present(c, s).take(k)).s, last_of(present(c, s), k), Draw::Not));
        }
    }

    /// A message that is refused before its first token.
    proof fn at_rest(self, c: Setup, s: State)
        requires self.mid(c, s),
        ensures
            self.busy(self, c, s, None), forall|d: Draw| !(d is Failed) ==> #[trigger] self.stopped_writing(self, c, s, d),
            forall|message: Bytes| #[trigger] self.stopped_reading(self, c, s, message),
    {
        reveal(HandshakeState::mid); reveal(HandshakeState::busy); reveal(HandshakeState::stopped_writing); reveal(HandshakeState::stopped_reading);
        reveal(SymmetricState::stands);
        assert(present(c, s).take(0) =~= Seq::empty());
        assert forall|d: Draw| !(d is Failed) implies #[trigger] self.stopped_writing(self, c, s, d) by {
            assert(self.stopped(self, c, s, write_tokens(c, Walk { s, text: Seq::empty() }, present(c, s).take(0), ephemeral(c, d)).s, last_of(present(c, s), 0), d));
        }
        assert forall|message: Bytes| #[trigger] self.stopped_reading(self, c, s, message) by {
            assert(self.stopped(self, c, s, read_tokens(c, Walk { s, text: message }, present(c, s).take(0)).s, last_of(present(c, s), 0), Draw::Not));
        }
    }
}

impl HandshakeState {
    /// The fields, inside a message or between two: `s` is the model's state at the same point.
    #[verifier::opaque]
    pub open spec fn mid(self, c: Setup, s: State) -> bool {
        &&& setup_ok(c)
        &&& self.symmetricstate.stands(c, s)
        &&& self.rng.source() == c.rng && self.rng.ledger() == c.ledger
        &&& self.keys(c)
        &&& s.e matches Some(p) ==> self.e.on && self.e.inner.pair() == p
        &&& knows(self.rs, s.rs, c.suite.dh.publen) && knows(self.re, s.re, c.suite.dh.publen)
        &&& self.initiator == c.initiator
        &&& s.psks == psks_of(self.psks@)
        &&& messages(self.message_patterns@) == c.pattern.messages && has_psk(self.params.handshake.modifiers.list@) == c.pattern.psk
        &&& self.params.handshake.chosen() == Some(c.pattern)
        &&& self.pattern_position == s.pos
    }

    /// The party's own keys.
    pub open spec fn keys(self, c: Setup) -> bool {
        &&& self.s.inner.fns() == c.suite.dh && self.e.inner.fns() == c.suite.dh
        &&& self.s.on == (c.s is Some) && (c.s matches Some(p) ==> self.s.inner.pair() == p)
        &&& self.fixed_ephemeral == (c.fixed_e is Some) && (c.fixed_e matches Some(p) ==> self.e.inner.pair() == p)
    }

    /// The two objects that Split() fills, and nothing before it.
    pub open spec fn splits(self, c: Setup, s: State) -> bool {
        &&& cipher_of(self.cipherstates.0.cipher, c) && cipher_of(self.cipherstates.1.cipher, c)
        &&& match s.channels {
            Some((a, b)) => self.cipherstates.0.stands(c, a) && self.cipherstates.1.stands(c, b),
            None => !self.cipherstates.0.has_key && !self.cipherstates.1.has_key,
        }
    }

    /// What a message can change, whether it is written or read. All other fields are as they were.
    pub open spec fn moved_from(self, old: HandshakeState) -> bool {
        self == (HandshakeState {
            rng: self.rng, symmetricstate: self.symmetricstate, cipherstates: self.cipherstates, e: self.e, rs: self.rs, re: self.re,
            my_turn: self.my_turn, pattern_position: self.pattern_position, ..old
        })
    }

    /// The other party's keys, which a message that is written does not change; and the generator and the ephemeral key pair, unless one
    /// was drawn.
    pub open spec fn same_others(self, old: HandshakeState, d: Draw) -> bool {
        self.rs == old.rs && self.re == old.re && (d is Not ==> self.rng == old.rng && self.e.inner == old.e.inner)
    }

    /// `d` was drawn before, `e` with this step.
    proof fn others_stay(self, from: HandshakeState, old: HandshakeState, d: Draw, e: Draw)
        requires
            from.same_others(old, d), self.rs == from.rs, self.re == from.re,
            e is Not ==> d is Not && self.rng == from.rng && self.e.inner == from.e.inner,
        ensures self.same_others(old, e),
    {
    }

    /// All tokens are written: what the rest of the call starts from.
    #[verifier::spinoff_prover]
    proof fn tokens_done(self, at: HandshakeState, j: Journal, m: Writing, d: Draw, text: Bytes, begun: bool, buffer: Bytes)
        requires
            at.stands(m.c(), m.s()), at.my_turn, m.turn(), !finished(m.c(), m.s()), self.mid(m.c(), m.at(m.ts().len() as int, d).s), self.kept(at, m.s()),
            self.busy(at, m.c(), m.at(m.ts().len() as int, d).s, last_of(m.ts(), m.ts().len() as int)),
            m.stage(j, m.ts().len() as int, d, text, begun), text.len() <= buffer.len(), text == buffer.take(text.len() as int), rest_kept(buffer, m.before, text.len() as int),
        ensures ({
            let c = m.c();
            let s = m.s();
            let w = m.at(m.ts().len() as int, d);
            let x = encrypt_and_hash(c, w.s, m.payload);
            let size = text.len() + m.payload.len() + if keyed(w.s) { taglen() } else { 0 };
            &&& w.text == text && text.len() <= 200 && w.s.n < 1000 && w.s.pos == s.pos && m.partly(d, buffer)
            &&& size > m.room || size > maxmsglen() ==> !begun && j.ready(d) && j.as_before(m.j0) && m.refused(d, Refusal::Input)
            &&& self.symmetricstate.stands(c, w.s) && self.symmetricstate.inner.has_key == keyed(w.s) && self.pattern_position == s.pos
            &&& self.message_patterns@.len() == c.pattern.messages.len() && s.pos < self.message_patterns@.len()
            &&& self.cipherstates == at.cipherstates && at.splits(c, s) && s.channels is None && my_turn(c, s) && s.phase is Handshake
            &&& cipher_of(self.cipherstates.0.cipher, c) && cipher_of(self.cipherstates.1.cipher, c)
            &&& x.rs == w.s.rs && x.re == w.s.re && x.psks == w.s.psks && x.pos == w.s.pos && x.e == w.s.e
            &&& self.stopped_writing(at, c, s, d)
        }),
    {
        let c = m.c();
        let s = m.s();
        let ts = m.ts();
        self.stops_writing(at, m, j, ts.len() as int, d, text, begun);
        m.at_end(j, d, text, begun);
        m.left_there(j, ts.len() as int, d, text, begun, buffer);
        self.opens(c, s, m.at(ts.len() as int, d).s, ts);
        self.unsplit(at, c, s);
        m.ended(d, text);
        self.symmetricstate.shows(c, m.at(ts.len() as int, d).s);
    }

    /// The ephemeral key and the generator, which a message that is read does not change.
    pub open spec fn same_own(self, old: HandshakeState) -> bool { self.e == old.e && self.rng == old.rng }

    /// That, and a message that is not the last one, from the state `s`, does not touch the two objects that Split() fills.
    pub open spec fn unsplit_since(self, old: HandshakeState, c: Setup, s: State) -> bool {
        self.moved_from(old) && (s.pos + 1 < c.pattern.messages.len() ==> self.cipherstates == old.cipherstates)
    }

    /// Between two calls.
    pub open spec fn stands(self, c: Setup, s: State) -> bool {
        &&& self.mid(c, s) && self.splits(c, s)
        &&& s.phase is Handshake && holds(c, s)
        &&& self.my_turn == my_turn(c, s)
    }

    /// What a message leaves alone, up to its end. The model does not know of the ephemeral key of a message that failed.
    #[verifier::opaque]
    pub open spec fn kept(self, old: HandshakeState, s: State) -> bool {
        &&& self.s == old.s && self.fixed_ephemeral == old.fixed_ephemeral && self.initiator == old.initiator && self.params == old.params
        &&& self.psks == old.psks && self.my_turn == old.my_turn && self.message_patterns == old.message_patterns
        &&& self.pattern_position == old.pattern_position && self.cipherstates == old.cipherstates
        &&& self.e.inner.fns() == old.e.inner.fns()
        &&& s.e is Some || old.fixed_ephemeral ==> self.e.inner == old.e.inner
        &&& s.e is Some ==> self.e == old.e
        &&& self.symmetricstate.hasher.fns() == old.symmetricstate.hasher.fns()
        &&& rekeyed(self.symmetricstate.cipherstate.cipher, old.symmetricstate.cipherstate.cipher)
        &&& self.same_rng(old)
    }

    /// It draws from the same generator.
    pub open spec fn same_rng(self, old: HandshakeState) -> bool { self.rng.source() == old.rng.source() && self.rng.ledger() == old.rng.ledger() }

    /// After an error: every field is as it was, in all that a later call reads. The ephemeral key of a message that failed stays,
    /// but only until the message that sends one draws another.
    pub open spec fn unchanged(self, old: HandshakeState, s: State) -> bool {
        &&& self.s == old.s && self.e.inner.fns() == old.e.inner.fns() && self.fixed_ephemeral == old.fixed_ephemeral
        &&& s.e is Some ==> self.e == old.e
        &&& self.fixed_ephemeral ==> self.e.inner == old.e.inner
        &&& self.rs == old.rs && self.re == old.re && self.initiator == old.initiator && self.params == old.params && self.psks == old.psks
        &&& self.my_turn == old.my_turn && self.message_patterns == old.message_patterns && self.pattern_position == old.pattern_position
        &&& self.cipherstates == old.cipherstates && self.symmetricstate.as_was(old.symmetricstate) && self.same_rng(old)
    }

    /// What the code of a message asks of the fields.
    proof fn opens(self, c: Setup, s0: State, s: State, ts: Seq<noise::Token>)
        requires self.mid(c, s), !finished(c, s0), ts == present(c, s0), s.pos == s0.pos,
        ensures
            self.symmetricstate.stands(c, s), dh_ok(c.suite.dh), self.s.inner.fns() == c.suite.dh, self.e.inner.fns() == c.suite.dh,
            self.s.on == (c.s is Some), c.s matches Some(p) ==> self.s.inner.pair() == p && p.public.len() == c.suite.dh.publen,
            self.fixed_ephemeral == (c.fixed_e is Some), c.fixed_e matches Some(p) ==> self.e.inner.pair() == p && p.public == (c.suite.dh.public)(p.private),
            self.psks@.len() == 10, s.psks == psks_of(self.psks@),
            has_psk(self.params.handshake.modifiers.list@) == c.pattern.psk, self.rng.source() == c.rng, self.rng.ledger() == c.ledger,
            self.pattern_position == s.pos, s.pos < self.message_patterns@.len(), ts == tokens(self.message_patterns@[s.pos as int]@),
            self.message_patterns@.len() == c.pattern.messages.len(),
    {
        reveal(HandshakeState::mid); reveal(suite_ok);
    }

    /// The message is written: the call is being recorded, all its encryptions are made, and this is its answer.
    #[verifier::opaque]
    pub open spec fn wrote(self, j: Journal, j0: Journal, payload: Bytes, message: Bytes, len: usize) -> bool {
        let c = j0.setup();
        let s = j0.state();
        let ev = write_event(c, s, payload, message.len(), j.now().draw);
        let n = after_write(c, s, payload, ev.draw);
        &&& can(c, s, ev) && j.within(j0, ev, seals_of(c, s, ev))
        &&& len <= message.len() && ev.answer == Answer::Octets(message.take(len as int))
        &&& self.mid(c, State { pos: s.pos, channels: s.channels, ..n })
        &&& self.splits(c, n)
        &&& n.phase is Handshake && n.pos == s.pos + 1
        &&& my_turn(c, s) && !finished(c, s)
    }

    /// The message is not written, for this reason: nothing is recorded or encrypted, and what `restore` does not put back is as it was.
    #[verifier::opaque]
    pub open spec fn unwritten(self, old: HandshakeState, j: Journal, j0: Journal, payload: Bytes, room: nat, e: Error) -> bool {
        &&& j.ready(j.waiting()) && j.as_before(j0) && self.kept(old, j0.state()) && self.stopped_writing(old, j0.setup(), j0.state(), j.waiting())
        &&& refusal(e) is Some && can(j0.setup(), j0.state(), write_refusal(payload, room, j.waiting(), refusal(e).unwrap()))
    }

    /// What `_write_message` asks of the fields first.
    pub proof fn starts(self, c: Setup, s: State)
        requires self.stands(c, s),
        ensures
            self.mid(c, s), self.kept(self, s), setup_ok(c), holds(c, s), s.phase is Handshake, self.my_turn == my_turn(c, s),
            self.symmetricstate.stands(c, s), self.pattern_position == s.pos, self.message_patterns@.len() == c.pattern.messages.len(),
            self.busy(self, c, s, None), self.stopped_writing(self, c, s, Draw::Not), forall|message: Bytes| #[trigger] self.stopped_reading(self, c, s, message),
    {
        reveal(HandshakeState::mid); reveal(HandshakeState::kept);
        self.at_rest(c, s);
    }

    proof fn has_places(self, c: Setup, s: State)
        requires self.stands(c, s),
        ensures s.psks.len() == 10, self.psks@.len() == 10,
    {
        reveal(HandshakeState::mid);
    }

    /// Another pre-shared key is in its place, and the call is recorded.
    #[verifier::spinoff_prover]
    proof fn placed(self, from: HandshakeState, tracked j: &mut Journal, i: int, key: [u8; PSKLEN])
        requires
            old(j).inv(), from.stands(old(j).setup(), old(j).state()), 0 <= i < 10, self == (HandshakeState { psks: self.psks, ..from }),
            self.psks@ == from.psks@.update(i, Some(key)),
        ensures
            self.stands(j.setup(), j.state()), j.did(*old(j), Event { call: Call::SetPsk { at: i as nat, psk: key@ }, draw: Draw::Not, answer: Answer::Done }),
    {
        let c = j.setup();
        let s = j.state();
        let ev = Event { call: Call::SetPsk { at: i as nat, psk: key@ }, draw: Draw::Not, answer: Answer::Done };
        reveal(HandshakeState::mid);
        j.whole(ev);
        holds_step(c, s, ev);
        assert(psks_of(self.psks@) =~= s.psks.update(i, Some(key@)));
        self.symmetricstate.same(c, s, j.state());
    }

    /// What the functions that only read the fields give.
    pub proof fn reads_as(self, c: Setup, s: State)
        requires self.stands(c, s),
        ensures self.initiator == c.initiator, self.my_turn == my_turn(c, s), self.symmetricstate.inner.has_key == keyed(s),
    {
        reveal(HandshakeState::mid); reveal(SymmetricState::stands);
    }

    proof fn fails(self, old: HandshakeState, j: Journal, m: Writing, d: Draw, e: Error)
        requires self.kept(old, m.s()), self.stopped_writing(old, m.c(), m.s(), d), j.ready(d), j.as_before(m.j0), refusal(e) is Some, m.refused(d, refusal(e).unwrap()),
        ensures self.unwritten(old, j, m.j0, m.payload, m.room, e), j.waiting() == d,
    {
        reveal(HandshakeState::unwritten); reveal(Writing::refused);
        j.waits(d);
    }

    /// The payload is written too: `y0` is the state after the tokens, `from` the one after the payload, before Split().
    proof fn writes(self, old: HandshakeState, y0: HandshakeState, from: HandshakeState, j: Journal, m: Writing, d: Draw, message: Bytes, len: usize)
        requires
            y0.same_others(old, d), from.rs == y0.rs, from.re == y0.re, from.rng == y0.rng, from.e == y0.e,
            m.turn(), from.kept(old, m.s()), old.splits(m.c(), m.s()), m.s().channels is None, !finished(m.c(), m.s()), my_turn(m.c(), m.s()), m.s().phase is Handshake,
            m.room == message.len(), len <= message.len(), can(m.c(), m.s(), m.event(d)), j.within(m.j0, m.event(d), seals_of(m.c(), m.s(), m.event(d))),
            m.at(m.ts().len() as int, d).text + sealed_text(m.c(), m.at(m.ts().len() as int, d).s, m.payload) == message.take(len as int),
            self.rs == from.rs, self.re == from.re, self.rng == from.rng, self.e == from.e,
            ({
                let x = encrypt_and_hash(m.c(), m.at(m.ts().len() as int, d).s, m.payload);
                &&& self.mid(m.c(), x) && (self == from || self.moved_from(from))
                &&& if m.s().pos + 1 == m.c().pattern.messages.len() {
                    self.cipherstates.0.stands(m.c(), session::split(x).0) && self.cipherstates.1.stands(m.c(), session::split(x).1)
                } else { self == from }
            }),
            y0.busy(old, m.c(), m.at(m.ts().len() as int, d).s, last_of(m.ts(), m.ts().len() as int)), y0.kept(old, m.s()),
            self.has_sealed(m.c(), encrypt_and_hash(m.c(), m.at(m.ts().len() as int, d).s, m.payload), m.s().pos + 1 == m.c().pattern.messages.len()),
            !keyed(m.at(m.ts().len() as int, d).s) ==> self.symmetricstate.cipherstate == y0.symmetricstate.cipherstate,
        ensures
            self.wrote(j, m.j0, m.payload, message, len), self.unsplit_since(old, m.c(), m.s()), self.same_others(old, j.now().draw), j.now().draw == d,
            self.settled(old, m.c(), m.s(), after_write(m.c(), m.s(), m.payload, d)),
    {
        reveal(HandshakeState::wrote); reveal(HandshakeState::kept);
        from.itself();
        m.ended(d, m.at(m.ts().len() as int, d).text);
        self.settles(y0, old, m.c(), m.s(), m.at(m.ts().len() as int, d).s, last_of(m.ts(), m.ts().len() as int),
            encrypt_and_hash(m.c(), m.at(m.ts().len() as int, d).s, m.payload), after_write(m.c(), m.s(), m.payload, d));
        j.begun(m.j0, m.event(d), seals_of(m.c(), m.s(), m.event(d)));
    }

    proof fn wrote_last(self, j: Journal, j0: Journal, payload: Bytes, message: Bytes, len: usize)
        requires self.wrote(j, j0, payload, message, len),
        ensures self.pattern_position < self.message_patterns.len(),
    {
        reveal(HandshakeState::wrote); reveal(HandshakeState::mid);
    }

    /// The message is written, and with its answer the call is recorded whole.
    #[verifier::spinoff_prover]
    proof fn write_done(self, from: HandshakeState, tracked j: &mut Journal, j0: Journal, payload: Bytes, message: Bytes, len: usize)
        requires
            from.wrote(*old(j), j0, payload, message, len), holds(j0.setup(), j0.state()), setup_ok(j0.setup()), j0.state().phase is Handshake,
            self == (HandshakeState { pattern_position: self.pattern_position, my_turn: false, ..from }), self.pattern_position == from.pattern_position + 1,
        ensures
            self.stands(j.setup(), j.state()), j.did(j0, j.last()), j.last().draw == old(j).now().draw,
            j.last().call == (Call::Write { payload, room: message.len() }), answers(Ok(len), message, j.last().answer),
            j.state() == after_write(j0.setup(), j0.state(), payload, j.last().draw),
    {
        reveal(HandshakeState::wrote); reveal(HandshakeState::mid); reveal(SymmetricState::stands);
        let c = j0.setup();
        let s = j0.state();
        let ev = write_event(c, s, payload, message.len(), j.now().draw);
        j.begun(j0, ev, seals_of(c, s, ev));
        j.answer(j0, ev);
        holds_step(c, s, ev);
    }

    /// The message is read, but not recorded yet.
    #[verifier::opaque]
    pub open spec fn got(self, j0: Journal, message: Bytes, out: Bytes, len: usize) -> bool {
        let c = j0.setup();
        let s = j0.state();
        let ev = read_event(c, s, message, out.len());
        let n = after_read(c, s, message);
        &&& can(c, s, ev) && len <= out.len() && ev.answer == Answer::Octets(out.take(len as int)) && n.sealed == s.sealed
        &&& self.mid(c, State { pos: s.pos, channels: s.channels, ..n })
        &&& self.splits(c, n)
        &&& n.phase is Handshake && n.pos == s.pos + 1
        &&& !my_turn(c, s) && !finished(c, s)
    }

    /// The message is not read, for this reason. What `restore` does not put back is as it was.
    #[verifier::opaque]
    pub open spec fn unread(self, old: HandshakeState, j0: Journal, message: Bytes, room: nat, e: Error) -> bool {
        self.kept(old, j0.state()) && self.stopped_reading(old, j0.setup(), j0.state(), message)
            && refusal(e) is Some && can(j0.setup(), j0.state(), read_refusal(message, room, refusal(e).unwrap()))
    }

    proof fn misses(self, old: HandshakeState, m: Reading, e: Error)
        requires self.kept(old, m.s()), self.stopped_reading(old, m.c(), m.s(), m.message), refusal(e) is Some, m.refused(refusal(e).unwrap()),
        ensures self.unread(old, m.j0, m.message, m.room, e),
    {
        reveal(HandshakeState::unread); reveal(Reading::refused);
    }

    /// One step inside a message that is read: a key of the other party may have come with it.
    proof fn learned(self, from: HandshakeState, old: HandshakeState, c: Setup, s0: State, s: State, n: State)
        requires
            from.mid(c, s), from.kept(old, s0), self.symmetricstate.stands(c, n),
            knows(self.rs, n.rs, c.suite.dh.publen), knows(self.re, n.re, c.suite.dh.publen), n.psks == s.psks, n.pos == s.pos, n.e == s.e, self.same_rng(from),
            self.s == from.s, self.e == from.e, self.fixed_ephemeral == from.fixed_ephemeral, self.initiator == from.initiator,
            self.params == from.params, self.psks == from.psks, self.my_turn == from.my_turn, self.message_patterns == from.message_patterns,
            self.pattern_position == from.pattern_position, self.cipherstates == from.cipherstates,
        ensures self.mid(c, n), self.kept(old, s0),
    {
        reveal(HandshakeState::mid); reveal(HandshakeState::kept);
        self.symmetricstate.shows(c, n);
        from.symmetricstate.shows(c, s);
    }

    /// Only the other party's keys and the symmetric state were changed by a message that is not read.
    proof fn spoilt(self, from: HandshakeState, old: HandshakeState, c: Setup, s0: State, s: State)
        requires
            from.kept(old, s0), from.symmetricstate.stands(c, s), self.symmetricstate.stands(c, s), self.same_rng(from),
            self.s == from.s, self.e == from.e, self.fixed_ephemeral == from.fixed_ephemeral, self.initiator == from.initiator,
            self.params == from.params, self.psks == from.psks, self.my_turn == from.my_turn, self.message_patterns == from.message_patterns,
            self.pattern_position == from.pattern_position, self.cipherstates == from.cipherstates,
        ensures self.kept(old, s0),
    {
        reveal(HandshakeState::kept);
        self.symmetricstate.shows(c, s);
        from.symmetricstate.shows(c, s);
    }

    proof fn reads(self, old: HandshakeState, from: HandshakeState, m: Reading, out: Bytes, len: usize)
        requires
            m.stage(m.ts().len() as int), m.turn(), from.kept(old, m.s()), old.splits(m.c(), m.s()), m.s().channels is None, !finished(m.c(), m.s()), !my_turn(m.c(), m.s()), m.s().phase is Handshake,
            m.room == out.len(), len <= out.len(),
            ({
                let w = m.at(m.ts().len() as int);
                let x = decrypt_and_hash(w.s, w.text);
                &&& opened_text(m.c(), w.s, w.text) == Some(out.take(len as int))
                &&& self.mid(m.c(), x) && self.moved_from(from)
                &&& if m.s().pos + 1 == m.c().pattern.messages.len() {
                    self.cipherstates.0.stands(m.c(), session::split(x).0) && self.cipherstates.1.stands(m.c(), session::split(x).1)
                } else { self == from }
            }),
        ensures self.got(m.j0, m.message, out, len), self.unsplit_since(old, m.c(), m.s()),
    {
        reveal(HandshakeState::got); reveal(HandshakeState::kept);
        m.at_end();
    }

    proof fn read_last(self, j0: Journal, message: Bytes, out: Bytes, len: usize)
        requires self.got(j0, message, out, len),
        ensures self.pattern_position < self.message_patterns.len(),
    {
        reveal(HandshakeState::got); reveal(HandshakeState::mid);
    }

    /// The message is read, and the call is recorded whole.
    #[verifier::spinoff_prover]
    proof fn read_done(self, from: HandshakeState, tracked j: &mut Journal, message: Bytes, out: Bytes, len: usize)
        requires
            old(j).inv(), from.got(*old(j), message, out, len), holds(old(j).setup(), old(j).state()), setup_ok(old(j).setup()), old(j).state().phase is Handshake,
            self == (HandshakeState { pattern_position: self.pattern_position, my_turn: true, ..from }), self.pattern_position == from.pattern_position + 1,
        ensures
            self.stands(j.setup(), j.state()), j.did(*old(j), j.last()),
            j.last().call == (Call::Read { message, room: out.len() }), answers(Ok(len), out, j.last().answer),
            j.state() == after_read(old(j).setup(), old(j).state(), message),
    {
        reveal(HandshakeState::got); reveal(HandshakeState::mid); reveal(SymmetricState::stands);
        let c = j.setup();
        let s = j.state();
        let ev = read_event(c, s, message, out.len());
        j.whole(ev);
        holds_step(c, s, ev);
    }

    /// A key pair that was drawn, or not, before anything else was done to the fields.
    proof fn drew(self, from: HandshakeState, old: HandshakeState, s: State)
        requires
            from.kept(old, s), s.e is None, !from.fixed_ephemeral, self.e.inner.fns() == from.e.inner.fns(),
            self.symmetricstate == from.symmetricstate, self.same_rng(from),
            self.s == from.s, self.fixed_ephemeral == from.fixed_ephemeral, self.initiator == from.initiator,
            self.params == from.params, self.psks == from.psks, self.my_turn == from.my_turn, self.message_patterns == from.message_patterns,
            self.pattern_position == from.pattern_position, self.cipherstates == from.cipherstates,
        ensures self.kept(old, s),
    {
        reveal(HandshakeState::kept);
    }

    /// What it knows of the other party.
    proof fn others(self, c: Setup, s: State)
        requires self.mid(c, s),
        ensures knows(self.rs, s.rs, c.suite.dh.publen), knows(self.re, s.re, c.suite.dh.publen),
    {
        reveal(HandshakeState::mid);
    }

    /// The two cipher states are still those from before the message.
    proof fn unsplit(self, at: HandshakeState, c: Setup, s0: State)
        requires self.kept(at, s0), at.splits(c, s0),
        ensures self.cipherstates == at.cipherstates, self.splits(c, s0),
    {
        reveal(HandshakeState::kept);
    }

    proof fn itself(self)
        ensures self.moved_from(self),
    {
    }

    /// Split() fills the two cipher states and leaves what a message is made with.
    proof fn filled(self, from: HandshakeState, c: Setup, s: State)
        requires
            from.mid(c, s), self.symmetricstate.stands(c, s), self.same_rng(from), self.s == from.s, self.e == from.e, self.fixed_ephemeral == from.fixed_ephemeral,
            self.rs == from.rs, self.re == from.re, self.initiator == from.initiator, self.params == from.params, self.psks == from.psks,
            self.message_patterns == from.message_patterns, self.pattern_position == from.pattern_position, self.my_turn == from.my_turn,
        ensures self.mid(c, s), self.moved_from(from),
    {
        reveal(HandshakeState::mid);
    }

    /// One step inside a message: the symmetric state moved to `n`, and the ephemeral key with it if it was drawn.
    proof fn moved(self, from: HandshakeState, old: HandshakeState, c: Setup, s0: State, s: State, n: State)
        requires
            from.mid(c, s), from.kept(old, s0), self.symmetricstate.stands(c, n), self.same_rng(from),
            n.rs == s.rs, n.re == s.re, n.psks == s.psks, n.pos == s.pos,
            self.s == from.s, self.fixed_ephemeral == from.fixed_ephemeral, self.rs == from.rs, self.re == from.re, self.initiator == from.initiator,
            self.params == from.params, self.psks == from.psks, self.my_turn == from.my_turn, self.message_patterns == from.message_patterns,
            self.pattern_position == from.pattern_position, self.cipherstates == from.cipherstates,
            self.e == from.e && n.e == s.e || {
                &&& s0.e is None && self.e.on && self.e.inner.fns() == c.suite.dh && n.e == Some(self.e.inner.pair())
                &&& from.fixed_ephemeral ==> self.e.inner == from.e.inner
            },
        ensures self.mid(c, n), self.kept(old, s0),
    {
        reveal(HandshakeState::mid); reveal(HandshakeState::kept);
        self.symmetricstate.shows(c, n);
        from.symmetricstate.shows(c, s);
    }

    /// What Initialize() is given with these arguments.
    pub open spec fn setup_of(
        cipherstate: CipherState, hasher: Box<dyn Hash>, s: Toggle<Box<dyn Dh>>, e: Toggle<Box<dyn Dh>>, fixed_ephemeral: bool,
        rs: Toggle<[u8; MAXDHLEN]>, initiator: bool, params: NoiseParams, psks: Seq<Option<[u8; PSKLEN]>>, prologue: Bytes, rng: Box<dyn Random>,
    ) -> Setup {
        Setup {
            suite: Suite { dh: s.inner.fns(), cipher: cipherstate.cipher.fns(), hash: hasher.fns() },
            name: encode_utf8(params.name@),
            prologue,
            pattern: params.handshake.chosen().unwrap(),
            initiator,
            s: if s.on { Some(s.inner.pair()) } else { None },
            rs: if rs.on { Some(rs.inner@.take(s.inner.fns().publen as int)) } else { None },
            fixed_e: if fixed_ephemeral { Some(e.inner.pair()) } else { None },
            psks: psks_of(psks),
            rng: rng.source(),
            ledger: rng.ledger(),
        }
    }

    #[verifier::spinoff_prover]
    #[verifier::loop_isolation(false)]
    pub fn new(
        rng: Box<dyn Random>,
        cipherstate: CipherState,
        hasher: Box<dyn Hash>,
        s: Toggle<Box<dyn Dh>>,
        e: Toggle<Box<dyn Dh>>,
        fixed_ephemeral: bool,
        rs: Toggle<[u8; MAXDHLEN]>,
        re: Toggle<[u8; MAXDHLEN]>,
        initiator: bool,
        params: NoiseParams,
        psks: &[Option<[u8; PSKLEN]>; 10],
        prologue: &[u8],
        cipherstates: CipherStates,
        Tracked(j): Tracked<&mut Journal>,
    ) -> (r: Result<HandshakeState, Error>)
        requires
            old(j).inv(), old(j).state() == initial(),
            old(j).setup() == Self::setup_of(cipherstate, hasher, s, e, fixed_ephemeral, rs, initiator, params, psks@, prologue@, rng),
            suite_ok(old(j).setup().suite), e.inner.fns() == s.inner.fns(), !e.on, !re.on, clean(re.inner@, 0), clean(rs.inner@, if rs.on { s.inner.fns().publen as int } else { 0 }),
            s.on ==> s.inner.pair().public == (s.inner.fns().public)(s.inner.pair().private),
            fixed_ephemeral ==> e.inner.pair().public == (s.inner.fns().public)(e.inner.pair().private),
            cipher_of(cipherstate.cipher, old(j).setup()), cipher_of(cipherstates.0.cipher, old(j).setup()), cipher_of(cipherstates.1.cipher, old(j).setup()),
            !cipherstates.0.has_key, !cipherstates.1.has_key,
        ensures
            match r {
                Ok(h) => {
                    &&& h.stands(j.setup(), j.state())
                    &&& j.did(*old(j), Event { call: Call::Start, draw: Draw::Not, answer: Answer::Done })
                    &&& params.handshake.chosen() is Some && can_start(old(j).setup()) && h.params == params
                    // the objects of the host are the ones given; the hash object has the last thing that was hashed for the start
                    &&& h.rng == rng && h.s == s && h.e == e && h.cipherstates == cipherstates && h.symmetricstate.cipherstate == cipherstate
                    &&& spent(h.symmetricstate.hasher.data(), last_hashed(j.setup(), j.state()))
                },
                Err(e) => *j == *old(j) && if params.handshake.chosen() is None { e is Pattern && params.handshake.problem() == Some(e->Pattern_0) } else { !can_start(old(j).setup()) },
            },
    {
        let ghost c = j.setup();
        proof { assert(dh_ok(c.suite.dh)); reveal(SymmetricState::stands); reveal(HandshakeState::mid); }
        if (s.is_on() && e.is_on() && s.inner.pub_len() != e.inner.pub_len()) // [port, T5]
            || (s.is_on() && rs.is_on() && s.inner.pub_len() > rs.inner.len()) // [port, T5]
            || (s.is_on() && re.is_on() && s.inner.pub_len() > re.inner.len()) // [port, T5]
        {
            return Err(InitStage::ValidateKeyLengths.into());
        }

        let tokens = HandshakeTokens::try_from(&params.handshake)?;
        proof {
            with_psk_flag(super::params::patterns::name_of(params.handshake.pattern), params.handshake.modifiers.list@);
            standard_shaped(c);
        }

        let mut symmetricstate = SymmetricState::new(cipherstate, hasher);

        symmetricstate.initialize(params.name.as_str(), Ghost(c)); // [port, T4]
        let ghost s0 = State { phase: Phase::Handshake, rs: c.rs, psks: c.psks, ..initial() };
        proof { assert(symmetricstate.stands(c, s0)); symmetricstate.shows(c, s0); }
        let ghost y0 = symmetricstate;
        symmetricstate.mix_hash(prologue, Ghost(c), Ghost(Seq::empty()));
        proof { symmetricstate.hashed(y0, c, s0, prologue@); }
        let ghost s1 = session::mix_hash(s0, c.prologue);
        proof { assert(s0.hashed =~= Seq::empty()); }
        let ghost s2 = hash_known(c, s1, c.pattern.pre_initiator, true);
        let ghost s3 = hash_known(c, s2, c.pattern.pre_responder, false);

        let pub_len = s.inner.pub_len(); // [port, T5]
        if initiator {
            let mut i = 0; // [port, T2]
            while i < tokens.premsg_pattern_i.len() // [port, T2]
                invariant
                    i <= tokens.premsg_pattern_i@.len() <= 1, super::params::patterns::tokens(tokens.premsg_pattern_i@) == c.pattern.pre_initiator,
                    c.pattern.pre_initiator.len() == 1 ==> c.pattern.pre_initiator[0] is S,
                    symmetricstate.stands(c, if i == 0 { s1 } else { s2 }), symmetricstate.cipherstate == cipherstate,
                    spent(symmetricstate.hasher.data(), last_hashed(c, if i == 0 { s1 } else { s2 })), i > 0 ==> c.s is Some,
                    s2 == hash_known(c, s1, c.pattern.pre_initiator, true), c.initiator,
                    s.on == (c.s is Some), c.s matches Some(p) ==> s.inner.pair() == p,
                decreases tokens.premsg_pattern_i@.len() - i,
            {
                proof { assert(super::params::patterns::tokens(tokens.premsg_pattern_i@)[i as int] == token(tokens.premsg_pattern_i@[i as int])); }
                symmetricstate.mix_hash(
                    match tokens.premsg_pattern_i[i] { // [port, T2]
                        Token::S => &s,
                        Token::E => &e,
                        _ => unreached(), // [port, T4]
                    }
                    .get()
                    .ok_or(StateProblem::MissingKeyMaterial)?
                    .pubkey(),
                    Ghost(c), Ghost(s1.hashed),
                );
                i += 1; // [port, T2]
            }
            let mut i = 0; // [port, T2]
            while i < tokens.premsg_pattern_r.len() // [port, T2]
                invariant
                    i <= tokens.premsg_pattern_r@.len() <= 1, super::params::patterns::tokens(tokens.premsg_pattern_r@) == c.pattern.pre_responder,
                    c.pattern.pre_responder.len() == 1 ==> c.pattern.pre_responder[0] is S,
                    symmetricstate.stands(c, if i == 0 { s2 } else { s3 }), symmetricstate.cipherstate == cipherstate,
                    spent(symmetricstate.hasher.data(), last_hashed(c, if i == 0 { s2 } else { s3 })), i > 0 ==> c.rs is Some,
                    s3 == hash_known(c, s2, c.pattern.pre_responder, false), c.initiator,
                    knows(rs, c.rs, pub_len as nat), pub_len <= MAXDHLEN,
                decreases tokens.premsg_pattern_r@.len() - i,
            {
                proof { assert(super::params::patterns::tokens(tokens.premsg_pattern_r@)[i as int] == token(tokens.premsg_pattern_r@[i as int])); }
                symmetricstate.mix_hash(
                    &match tokens.premsg_pattern_r[i] { // [port, T2]
                        Token::S => &rs,
                        Token::E => &re,
                        _ => unreached(), // [port, T4]
                    }
                    .get()
                    .ok_or(StateProblem::MissingKeyMaterial)?[..pub_len],
                    Ghost(c), Ghost(s2.hashed),
                );
                i += 1; // [port, T2]
            }
        } else {
            let mut i = 0; // [port, T2]
            while i < tokens.premsg_pattern_i.len() // [port, T2]
                invariant
                    i <= tokens.premsg_pattern_i@.len() <= 1, super::params::patterns::tokens(tokens.premsg_pattern_i@) == c.pattern.pre_initiator,
                    c.pattern.pre_initiator.len() == 1 ==> c.pattern.pre_initiator[0] is S,
                    symmetricstate.stands(c, if i == 0 { s1 } else { s2 }), symmetricstate.cipherstate == cipherstate,
                    spent(symmetricstate.hasher.data(), last_hashed(c, if i == 0 { s1 } else { s2 })), i > 0 ==> c.rs is Some,
                    s2 == hash_known(c, s1, c.pattern.pre_initiator, true), !c.initiator,
                    knows(rs, c.rs, pub_len as nat), pub_len <= MAXDHLEN,
                decreases tokens.premsg_pattern_i@.len() - i,
            {
                proof { assert(super::params::patterns::tokens(tokens.premsg_pattern_i@)[i as int] == token(tokens.premsg_pattern_i@[i as int])); }
                symmetricstate.mix_hash(
                    &match tokens.premsg_pattern_i[i] { // [port, T2]
                        Token::S => &rs,
                        Token::E => &re,
                        _ => unreached(), // [port, T4]
                    }
                    .get()
                    .ok_or(StateProblem::MissingKeyMaterial)?[..pub_len],
                    Ghost(c), Ghost(s1.hashed),
                );
                i += 1; // [port, T2]
            }
            let mut i = 0; // [port, T2]
            while i < tokens.premsg_pattern_r.len() // [port, T2]
                invariant
                    i <= tokens.premsg_pattern_r@.len() <= 1, super::params::patterns::tokens(tokens.premsg_pattern_r@) == c.pattern.pre_responder,
                    c.pattern.pre_responder.len() == 1 ==> c.pattern.pre_responder[0] is S,
                    symmetricstate.stands(c, if i == 0 { s2 } else { s3 }), symmetricstate.cipherstate == cipherstate,
                    spent(symmetricstate.hasher.data(), last_hashed(c, if i == 0 { s2 } else { s3 })), i > 0 ==> c.s is Some,
                    s3 == hash_known(c, s2, c.pattern.pre_responder, false), !c.initiator,
                    s.on == (c.s is Some), c.s matches Some(p) ==> s.inner.pair() == p,
                decreases tokens.premsg_pattern_r@.len() - i,
            {
                proof { assert(super::params::patterns::tokens(tokens.premsg_pattern_r@)[i as int] == token(tokens.premsg_pattern_r@[i as int])); }
                symmetricstate.mix_hash(
                    match tokens.premsg_pattern_r[i] { // [port, T2]
                        Token::S => &s,
                        Token::E => &e,
                        _ => unreached(), // [port, T4]
                    }
                    .get()
                    .ok_or(StateProblem::MissingKeyMaterial)?
                    .pubkey(),
                    Ghost(c), Ghost(s2.hashed),
                );
                i += 1; // [port, T2]
            }
        }

        let h = HandshakeState {
            rng,
            symmetricstate,
            cipherstates,
            s,
            e,
            fixed_ephemeral,
            rs,
            re,
            initiator,
            params,
            psks: *psks,
            my_turn: initiator,
            message_patterns: tokens.msg_patterns,
            pattern_position: 0,
        };
        proof {
            let ev = Event { call: Call::Start, draw: Draw::Not, answer: Answer::Done };
            assert(s3 == started(c));
            assert(can(c, initial(), ev));
            holds_start(c);
            holds_step(c, initial(), ev);
            j.whole(ev);
        }
        Ok(h)
    }

    pub fn dh_len(&self) -> (r: usize)
        ensures r == self.s.inner.fns().dhlen,
    {
        self.s.inner.dh_len() // [port, T5]
    }

    pub fn pub_len(&self) -> (r: usize)
        ensures r == self.s.inner.fns().publen,
    {
        self.s.inner.pub_len() // [port, T5]
    }

    fn dh(&self, token: DhToken, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>) -> (r: Result<[u8; MAXDHLEN], Error>)
        requires self.mid(c, s), needs_e(c, super::params::patterns::token(Token::Dh(token))) ==> s.e is Some,
        ensures ({
            let t = super::params::patterns::token(Token::Dh(token));
            match r {
                Ok(out) => lacking(c, s, t) is None && dh_output(c, s, t) == Some(out@.take(c.suite.dh.dhlen as int)),
                Err(e) => refusal(e) is Some && lacking(c, s, t) == refusal(e),
            }
        }),
    {
        proof { reveal(HandshakeState::mid); }
        let mut dh_out = [0_u8; MAXDHLEN];
        let (dh, key) = match (token, self.is_initiator()) {
            (DhToken::Ee, _) => (&self.e, &self.re),
            (DhToken::Ss, _) => (&self.s, &self.rs),
            (DhToken::Se, true) | (DhToken::Es, false) => (&self.s, &self.re),
            (DhToken::Es, true) | (DhToken::Se, false) => (&self.e, &self.rs),
        };
        if !(dh.is_on() && key.is_on()) {
            return Err(StateProblem::MissingKeyMaterial.into());
        }
        dh.inner.dh(&key.inner, &mut dh_out)?; // [port, T5]
        Ok(dh_out)
    }

    /// Check if this session was started with the "initiator" role.
    pub fn is_initiator(&self) -> (r: bool)
        ensures r == self.initiator,
    {
        self.initiator
    }

    /// This method will return `true` if the *previous* write payload was encrypted.
    ///
    /// See [Payload Security Properties](https://noiseprotocol.org/noise.html#payload-security-properties)
    /// for more information on the specific properties of your chosen handshake pattern.
    ///
    /// # Examples
    ///
    /// ```rust,ignore
    /// let mut session = Builder::new("Noise_NN_25519_AESGCM_SHA256".parse()?)
    ///     .build_initiator()?;
    ///
    /// // write message...
    ///
    /// assert!(session.was_write_payload_encrypted());
    /// ```
    pub fn was_write_payload_encrypted(&self) -> (r: bool)
        ensures r == self.symmetricstate.inner.has_key,
    {
        self.symmetricstate.has_key()
    }

    /// Between two tokens: `text` is what is written of the message. `at` is the session before it.
    pub open spec fn writing(self, at: HandshakeState, m: Writing, j: Journal, i: int, d: Draw, text: Bytes, begun: bool) -> bool {
        &&& self.mid(m.c(), m.at(i, d).s) && self.kept(at, m.s()) && self.same_others(at, d) && m.stage(j, i, d, text, begun) && j.setup() == m.c()
        &&& self.busy(at, m.c(), m.at(i, d).s, last_of(m.ts(), i))
        &&& m.turn() && !finished(m.c(), m.s()) && m.payload.len() <= isize::MAX
    }

    /// One token is written, or the message is refused.
    pub open spec fn write_on(self, from: HandshakeState, at: HandshakeState, m: Writing, j: Journal, i: int, d: Draw, text: Bytes, begun: bool, r: Result<usize, Error>) -> bool {
        &&& self.message_patterns == from.message_patterns && self.pattern_position == from.pattern_position
        &&& match r {
            Ok(n) => self.writing(at, m, j, i + 1, d, text.take(n as int), begun),
            Err(e) => self.unwritten(at, j, m.j0, m.payload, m.room, e) && self.same_others(at, j.waiting()),
        }
    }

    /// What the code of a token asks of the fields.
    proof fn departs(self, at: HandshakeState, m: Writing, j: Journal, i: int, d: Draw, text: Bytes, begun: bool)
        requires self.writing(at, m, j, i, d, text, begun), i < m.ts().len(),
        ensures ({
            let c = m.c();
            let w = m.at(i, d);
            let t = m.ts()[i];
            let n0 = passed(w.s, t);
            let lack = if t is S && c.s is None { Some(Refusal::MissingKeyMaterial) } else { lacking(c, w.s, t) };
            let more = match t { noise::Token::E => c.suite.dh.publen, noise::Token::S => static_size(c, w.s), _ => 0 };
            &&& self.symmetricstate.stands(c, w.s) && self.symmetricstate.stands(c, n0) && w.s.n < 1000 && w.s.pos == m.s().pos && dh_ok(c.suite.dh)
            &&& self.symmetricstate.inner.has_key == keyed(w.s) && hash_ok(c.suite.hash) && self.symmetricstate.hasher.fns() == c.suite.hash
            &&& self.symmetricstate.inner.h@.take(c.suite.hash.hashlen as int) == digest(c.suite.hash, c.name, w.s.hashed)
            &&& self.s.inner.fns() == c.suite.dh && self.e.inner.fns() == c.suite.dh && self.psks@.len() == 10 && w.s.psks == psks_of(self.psks@)
            &&& self.s.on == (c.s is Some) && (c.s matches Some(p) ==> self.s.inner.pair() == p && p.public.len() == c.suite.dh.publen)
            &&& self.fixed_ephemeral == (c.fixed_e is Some) && (c.fixed_e matches Some(p) ==> self.e.inner.pair() == p && p.public == (c.suite.dh.public)(p.private))
            &&& has_psk(self.params.handshake.modifiers.list@) == c.pattern.psk && self.rng.source() == c.rng && self.rng.ledger() == c.ledger
            &&& self.pattern_position == m.s().pos && self.pattern_position < self.message_patterns@.len()
            &&& m.ts() == tokens(self.message_patterns@[m.s().pos as int]@)
            &&& w.text == text && text.len() <= 200
            &&& needs_e(c, t) ==> w.s.e is Some
            &&& t matches noise::Token::Psk(n) ==> n < 10
            &&& !begun ==> j.ready(d) && j.as_before(m.j0)
            &&& lack matches Some(x) ==> !begun && m.refused(d, x)
            &&& text.len() + more > m.room ==> !begun && m.refused(d, Refusal::Input)
            &&& t is E ==> !begun && d is Not && m.s().e is None && (c.fixed_e is None ==> m.refused(Draw::Failed, Refusal::Rng))
            &&& t is S ==> !begun
            &&& !(t is E) && !(t is S) && lack is None ==> m.at(i + 1, d) == write_token(c, w, t, ephemeral(c, d)) && m.stage(j, i + 1, d, text, begun)
            &&& self.stopped_writing(at, c, m.s(), d) && 0 <= i
        }),
    {
        self.stops_writing(at, m, j, i, d, text, begun);
        m.token(j, i, d, text, begun);
        let c = m.c();
        let s = m.at(i, d).s;
        self.opens(c, m.s(), s, m.ts());
        self.symmetricstate.shows(c, s);
        self.symmetricstate.same(c, s, passed(s, m.ts()[i]));
    }

    /// The message's next token is "e". [port, T7] The arm of `_write_message`.
    #[verifier::spinoff_prover]
    fn write_e(
        &mut self, message: &mut [u8], byte_index: usize, Tracked(j): Tracked<&mut Journal>,
        Ghost(at): Ghost<HandshakeState>, Ghost(m): Ghost<Writing>, Ghost(i): Ghost<int>, Ghost(d): Ghost<Draw>,
    ) -> (r: (Result<usize, Error>, Ghost<Draw>))
        requires
            old(self).writing(at, m, *old(j), i, d, old(message)@.take(byte_index as int), false), i < m.ts().len(), m.ts()[i] is E,
            byte_index <= old(message)@.len(), old(message)@.len() == m.room, rest_kept(old(message)@, m.before, byte_index as int),
        ensures
            message@.len() == old(message)@.len(), r.0 matches Ok(n) ==> n <= message@.len() && rest_kept(message@, m.before, n as int),
            r.0 is Err ==> m.partly(j.waiting(), message@),
            self.write_on(*old(self), at, m, *j, i, r.1@, message@, false, r.0),
    {
        hide(HandshakeState::same_others);
        let ghost c = m.c();
        let ghost s0 = m.s();
        let ghost w = m.at(i, d);
        let ghost t0 = message@.take(byte_index as int);
        let ghost y0 = *self;
        let ghost y1 = *j;
        let ghost n0 = passed(w.s, m.ts()[i]);
        proof { self.departs(at, m, *j, i, d, t0, false); m.left_there(*j, i, d, t0, false, message@); }
        let ghost mut d2 = Draw::Not;
        if byte_index + self.e.inner.pub_len() > message.len() { // [port, T5]
            proof { self.fails(at, *j, m, d, Error::Input); }
            return (Err(Error::Input), Ghost(d));
        }

        if !self.fixed_ephemeral {
            match journal::draw(&mut self.e.inner, &mut *self.rng, Tracked(j)) { // [port, T1, T4]
                Ok(()) => {},
                Err(err) => {
                    proof { self.stops_drawing(y0, at, m, y1, i, d, t0, false); }
                    proof { self.drew(y0, at, s0); self.others_stay(y0, at, d, Draw::Failed); self.fails(at, *j, m, Draw::Failed, err); }
                    return (Err(err), Ghost(d));
                },
            }
        }
        let pubkey = self.e.inner.pubkey(); // [port, T5]
        let ghost p = self.e.inner.pair();
        let ghost n1 = State { e: Some(p), ..n0 };
        message[byte_index..byte_index + pubkey.len()].copy_from_slice(pubkey);
        let byte_index = byte_index + pubkey.len();
        self.symmetricstate.mix_hash(pubkey, Ghost(c), Ghost(w.s.hashed));
        proof {
            assert(message@.take(byte_index as int) =~= t0 + pubkey@);
            m.e_written(y1, *j, i, p, t0);
            if c.fixed_e is None { d2 = Draw::Pair(p); }
            y0.symmetricstate.same(c, n0, n1);
            self.symmetricstate.hashed(y0.symmetricstate, c, n1, pubkey@);
        }
        if self.params.handshake.is_psk() {
            self.symmetricstate.mix_key(pubkey, Ghost(c), Ghost(session::mix_hash(n1, pubkey@)));
        }
        self.e.enable();
        proof { self.others_stay(y0, at, d, d2); self.moved(y0, at, c, s0, w.s, m.at(i + 1, d2).s); }
        proof { self.busied(y0, at, c, w.s, m.at(i + 1, d2).s, last_of(m.ts(), i), noise::Token::E); }
        (Ok(byte_index), Ghost(d2))
    }

    /// The message's next token is "s". [port, T7] The arm of `_write_message`.
    #[verifier::spinoff_prover]
    fn write_s(
        &mut self, i: usize, payload: &[u8], message: &mut [u8], byte_index: usize, Tracked(j): Tracked<&mut Journal>,
        Ghost(at): Ghost<HandshakeState>, Ghost(m): Ghost<Writing>, Ghost(d): Ghost<Draw>,
    ) -> (r: Result<usize, Error>)
        requires
            old(self).writing(at, m, *old(j), i as int, d, old(message)@.take(byte_index as int), false), i < m.ts().len(), m.ts()[i as int] is S,
            byte_index <= old(message)@.len(), old(message)@.len() == m.room, rest_kept(old(message)@, m.before, byte_index as int), payload@ == m.payload,
        ensures
            message@.len() == old(message)@.len(), r matches Ok(n) ==> n <= message@.len() && rest_kept(message@, m.before, n as int),
            r is Err ==> m.partly(j.waiting(), message@),
            self.write_on(*old(self), at, m, *j, i as int, d, message@, keyed(m.at(i as int, d).s), r),
    {
        let ghost c = m.c();
        let ghost s0 = m.s();
        let ghost w = m.at(i as int, d);
        let ghost t0 = message@.take(byte_index as int);
        let ghost y0 = *self;
        let ghost y1 = *j;
        let ghost n0 = passed(w.s, m.ts()[i as int]);
        proof {
            self.departs(at, m, *j, i as int, d, t0, false);
            m.left_there(*j, i as int, d, t0, false, message@);
            assert(m.ts().len() == self.message_patterns@[s0.pos as int].len());
        }
        if !self.s.is_on() {
            proof { self.fails(at, *j, m, d, Error::State(StateProblem::MissingKeyMaterial)); }
            return Err(StateProblem::MissingKeyMaterial.into());
        }
        let tag_len = if self.symmetricstate.has_key() { TAGLEN } else { 0 };
        if byte_index + self.s.inner.pub_len() + tag_len > message.len() { // [port, T5]
            proof { self.fails(at, *j, m, d, Error::Input); }
            return Err(Error::Input);
        }
        proof { m.at_s(*j, i as int, d, t0); }
        // [fix F1] What can still go wrong is found out before the first encryption: after it, the next attempt would use this key and nonce again.
        if self.symmetricstate.has_key() {
            match self.check_rest(i + 1, byte_index + self.s.inner.pub_len() + tag_len, payload.len(), message.len(), Ghost(c), Ghost(w.s)) {
                Ok(()) => {},
                Err(err) => {
                    proof { m.rest_refused(*j, i as int, d, t0, refusal(err).unwrap()); self.fails(at, *j, m, d, err); }
                    return Err(err);
                },
            }
            proof { m.s_begins(j, i as int, d, t0); }
        }

        let byte_index = byte_index + self
            .symmetricstate
            .encrypt_and_mix_hash(self.s.inner.pubkey(), &mut message[byte_index..], Tracked(j), Ghost(m.place(d, seq![])), Ghost(n0))?; // [port, T1]
        proof {
            assert(message@.take(byte_index as int) =~= t0 + sealed_text(c, n0, c.s.unwrap().public));
            m.s_written(y1, *j, i as int, d, t0);
            self.moved(y0, at, c, s0, w.s, m.at(i + 1, d).s);
            self.busied(y0, at, c, w.s, m.at(i + 1, d).s, last_of(m.ts(), i as int), noise::Token::S);
        }
        Ok(byte_index)
    }

    /// Construct a message from `payload` (and pending handshake tokens if in handshake state),
    /// and write it to the `message` buffer.
    ///
    /// Returns the number of bytes written to `message`.
    ///
    /// # Errors
    ///
    /// Will result in `Error::Input` if the size of the output exceeds the max message
    /// length in the Noise Protocol (65535 bytes).
    #[verifier::spinoff_prover]
    pub fn write_message(&mut self, payload: &[u8], message: &mut [u8], Tracked(j): Tracked<&mut Journal>) -> (r: Result<usize, Error>)
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()), payload@.len() <= isize::MAX,
        ensures
            self.stands(j.setup(), j.state()), j.did(*old(j), j.last()), message@.len() == old(message)@.len(),
            j.last().call == (Call::Write { payload: payload@, room: old(message)@.len() }), answers(r, message@, j.last().answer),
            r is Err ==> self.unchanged(*old(self), old(j).state()), self.unsplit_since(*old(self), old(j).setup(), old(j).state()),
            self.same_others(*old(self), j.last().draw),
            r is Ok ==> self.settled(*old(self), j.setup(), old(j).state(), j.state()), r is Err ==> self.stopped_writing(*old(self), j.setup(), old(j).state(), j.last().draw),
            match r {
                Ok(n) => rest_kept(message@, old(message)@, n as int),
                Err(_) => (Writing { j0: *old(j), payload: payload@, room: message@.len(), before: old(message)@ }).partly(j.last().draw, message@),
            },
    {
        hide(HandshakeState::stands);
        let ghost j0 = *j;
        let ghost c = j.setup();
        let ghost s = j.state();
        proof { self.starts(c, s); }
        let checkpoint = self.checkpoint();
        match self._write_message(payload, message, Tracked(j)) {
            Ok(res) => {
                let ghost y0 = *self;
                proof { self.wrote_last(*j, j0, payload@, message@, res); }
                self.pattern_position += 1;
                self.my_turn = false;
                proof { self.write_done(y0, j, j0, payload@, message@, res); self.still_settled(y0, *old(self), c, s, j.state()); }
                Ok(res)
            },
            Err(err) => {
                let ghost y1 = *self;
                proof { reveal(HandshakeState::unwritten); }
                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));
                proof {
                    self.still_stopped(y1, *old(self), c, s, j.waiting(), Seq::empty());
                    let ev = write_refusal(payload@, message@.len(), j.waiting(), refusal(err).unwrap());
                    j.whole(ev);
                    assert(j.state() == s);
                }
                Err(err)
            },
        }
    }

    #[verifier::spinoff_prover]
    fn _write_message(&mut self, payload: &[u8], message: &mut [u8], Tracked(j): Tracked<&mut Journal>) -> (r: Result<usize, Error>)
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()), payload@.len() <= isize::MAX,
        ensures
            message@.len() == old(message)@.len(),
            match r {
                Ok(len) => {
                    &&& self.wrote(*j, *old(j), payload@, message@, len) && self.unsplit_since(*old(self), old(j).setup(), old(j).state())
                    &&& rest_kept(message@, old(message)@, len as int) && self.same_others(*old(self), j.now().draw)
                    &&& self.settled(*old(self), old(j).setup(), old(j).state(), after_write(old(j).setup(), old(j).state(), payload@, j.now().draw))
                },
                Err(e) => {
                    &&& self.same_others(*old(self), j.waiting())
                    &&& self.unwritten(*old(self), *j, *old(j), payload@, message@.len(), e)
                    &&& (Writing { j0: *old(j), payload: payload@, room: message@.len(), before: old(message)@ }).partly(j.waiting(), message@)
                },
            },
    {
        let ghost m = Writing { j0: *j, payload: payload@, room: message@.len(), before: message@ };
        let ghost c = m.c();
        let ghost s0 = m.s();
        let ghost ts = m.ts();
        proof { self.starts(c, s0); m.untouched(Draw::Not); }
        if !self.my_turn {
            proof { m.not_now(Refusal::NotTurnToWrite); self.fails(*self, *j, m, Draw::Not, Error::State(StateProblem::NotTurnToWrite)); }
            return Err(StateProblem::NotTurnToWrite.into());
        } else if self.pattern_position >= self.message_patterns.len() {
            proof { m.not_now(Refusal::HandshakeAlreadyFinished); self.fails(*self, *j, m, Draw::Not, Error::State(StateProblem::HandshakeAlreadyFinished)); }
            return Err(StateProblem::HandshakeAlreadyFinished.into());
        }

        // what was drawn, and whether the call is recorded: it is, once nothing can go wrong any more
        let ghost mut d = Draw::Not;
        let ghost mut begun = false;
        proof {
            m.opened();
            self.opens(c, s0, s0, ts);
            assert(message@.take(0) =~= Seq::empty());
        }

        let mut byte_index = 0;
        let mut i = 0; // [port, T2]
        while i < self.message_patterns[self.pattern_position].len() // [port, T2]
            invariant
                m == (Writing { j0: *old(j), payload: payload@, room: old(message)@.len(), before: old(message)@ }), c == m.c(), s0 == m.s(), ts == m.ts(), payload@.len() <= isize::MAX,
                m.turn(), !finished(c, s0), self.pattern_position == s0.pos, s0.pos < self.message_patterns@.len(), ts == tokens(self.message_patterns@[s0.pos as int]@),
                i <= ts.len(), message@.len() == m.room, byte_index <= m.room, j.setup() == c,
                self.mid(c, m.at(i as int, d).s), self.kept(*old(self), s0), self.same_others(*old(self), d), self.busy(*old(self), c, m.at(i as int, d).s, last_of(ts, i as int)),
                m.stage(*j, i as int, d, message@.take(byte_index as int), begun), rest_kept(message@, m.before, byte_index as int),
            decreases ts.len() - i,
        {
            let ghost w = m.at(i as int, d);
            let ghost y0 = *self;
            let ghost n0 = passed(w.s, ts[i as int]);
            proof {
                self.departs(*old(self), m, *j, i as int, d, message@.take(byte_index as int), begun);
                m.left_there(*j, i as int, d, message@.take(byte_index as int), begun, message@);
                assert(ts[i as int] == token(self.message_patterns@[s0.pos as int]@[i as int]));
            }
            match self.message_patterns[self.pattern_position][i] { // [port, T2]
                Token::E => {
                    let (r, Ghost(drawn)) = self.write_e(message, byte_index, Tracked(j), Ghost(*old(self)), Ghost(m), Ghost(i as int), Ghost(d)); // [port, T7]
                    proof { d = drawn; }
                    byte_index = r?; // [port, T7]
                },
                Token::S => {
                    byte_index = self.write_s(i, payload, message, byte_index, Tracked(j), Ghost(*old(self)), Ghost(m), Ghost(d))?; // [port, T7]
                    proof { begun = keyed(w.s); }
                },
                Token::Psk(n) => match self.psks[usize::from(n)] {
                    Some(psk) => {
                        self.symmetricstate.mix_key_and_hash(&psk, Ghost(c), Ghost(n0));
                        proof { self.moved(y0, *old(self), c, s0, w.s, m.at(i + 1, d).s); }
                        proof { self.busied(y0, *old(self), c, w.s, m.at(i + 1, d).s, last_of(ts, i as int), ts[i as int]); }
                    },
                    None => {
                        proof { self.fails(*old(self), *j, m, d, Error::State(StateProblem::MissingPsk)); }
                        return Err(StateProblem::MissingPsk.into());
                    },
                },
                Token::Dh(t) => {
                    let dh_out = match self.dh(t, Ghost(c), Ghost(w.s)) { // [port, T4]
                        Ok(dh_out) => dh_out,
                        Err(err) => {
                            proof { self.fails(*old(self), *j, m, d, err); }
                            return Err(err);
                        },
                    };
                    self.symmetricstate.mix_key(&dh_out[..self.dh_len()], Ghost(c), Ghost(n0));
                    proof { self.moved(y0, *old(self), c, s0, w.s, m.at(i + 1, d).s); }
                    proof { self.busied(y0, *old(self), c, w.s, m.at(i + 1, d).s, last_of(ts, i as int), ts[i as int]); }
                },
            }
            i += 1; // [port, T2]
        }

        self.write_payload(payload, message, byte_index, Tracked(j), Ghost(*old(self)), Ghost(m), Ghost(d), Ghost(begun)) // [port, T7]
    }

    /// The tokens are written; the payload is next, and Split() after the last message. [port, T7] The end of `_write_message`.
    #[verifier::spinoff_prover]
    fn write_payload(
        &mut self, payload: &[u8], message: &mut [u8], byte_index: usize, Tracked(j): Tracked<&mut Journal>,
        Ghost(at): Ghost<HandshakeState>, Ghost(m): Ghost<Writing>, Ghost(d): Ghost<Draw>, Ghost(begun): Ghost<bool>,
    ) -> (r: Result<usize, Error>)
        requires
            payload@.len() <= isize::MAX, payload@ == m.payload, old(message)@.len() == m.room, byte_index <= m.room, m.turn(), !finished(m.c(), m.s()),
            at.stands(m.c(), m.s()), at.my_turn, old(j).setup() == m.c(), old(self).mid(m.c(), m.at(m.ts().len() as int, d).s), old(self).kept(at, m.s()), old(self).same_others(at, d),
            m.stage(*old(j), m.ts().len() as int, d, old(message)@.take(byte_index as int), begun), rest_kept(old(message)@, m.before, byte_index as int),
            old(self).busy(at, m.c(), m.at(m.ts().len() as int, d).s, last_of(m.ts(), m.ts().len() as int)),
        ensures
            message@.len() == old(message)@.len(),
            match r {
                Ok(len) => {
                    &&& self.wrote(*j, m.j0, payload@, message@, len) && self.unsplit_since(at, m.c(), m.s()) && rest_kept(message@, m.before, len as int)
                    &&& self.same_others(at, j.now().draw) && self.settled(at, m.c(), m.s(), after_write(m.c(), m.s(), payload@, j.now().draw))
                },
                Err(e) => self.unwritten(at, *j, m.j0, payload@, message@.len(), e) && m.partly(j.waiting(), message@) && self.same_others(at, j.waiting()),
            },
    {
        hide(HandshakeState::moved_from);
        hide(HandshakeState::unsplit_since);
        hide(HandshakeState::splits);
        hide(HandshakeState::stands);
        hide(HandshakeState::same_others);
        hide(Writing::partly);
        let ghost c = m.c();
        let ghost s0 = m.s();
        let ghost ts = m.ts();
        let ghost w = m.at(ts.len() as int, d);
        let ghost t0 = message@.take(byte_index as int);
        let ghost y0 = *self;
        let mut byte_index = byte_index;
        proof { self.tokens_done(at, *j, m, d, t0, begun, message@); }
        let tag_len = if self.symmetricstate.has_key() { TAGLEN } else { 0 };
        let target_len = byte_index + payload.len() + tag_len;
        if target_len > message.len() || target_len > MAXMSGLEN {
            proof { self.fails(at, *j, m, d, Error::Input); }
            return Err(Error::Input);
        }
        proof { m.payload_begins(j, d, t0, begun); }
        byte_index +=
            self.symmetricstate.encrypt_and_mix_hash(payload, &mut message[byte_index..], Tracked(j), Ghost(m.place(d, m.made(d))), Ghost(w.s))?; // [port, T1]
        let ghost x = encrypt_and_hash(c, w.s, payload@);
        proof {
            assert(message@.take(byte_index as int) == t0 + sealed_text(c, w.s, payload@)) by { assert(message@.take(byte_index as int) =~= t0 + sealed_text(c, w.s, payload@)); }
            self.moved(y0, at, c, s0, w.s, x);
        }
        let ghost y2 = *self;
        if self.pattern_position == (self.message_patterns.len() - 1) {
            self.symmetricstate.split(&mut self.cipherstates.0, &mut self.cipherstates.1, Ghost(c), Ghost(x));
            proof { self.filled(y2, c, x); }
        }
        proof { assert(self.has_sealed(c, x, s0.pos + 1 == c.pattern.messages.len())); }
        proof { self.writes(at, y0, y2, *j, m, d, message@, byte_index); }
        Ok(byte_index)
    }

    /// [fix F1] Whether the tokens from `from` on, none of which adds to the message, and the payload can still be written.
    fn check_rest(&self, from: usize, byte_index: usize, payload_len: usize, room: usize, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>) -> (r: Result<(), Error>)
        requires
            self.mid(c, s), !finished(c, s), from <= present(c, s).len(), message_shaped(present(c, s)),
            forall|k: int| from <= k < present(c, s).len() ==> (needs_e(c, #[trigger] present(c, s)[k]) ==> s.e is Some) && !(present(c, s)[k] is E) && !(present(c, s)[k] is S),
            byte_index <= 1000, payload_len <= isize::MAX,
        ensures
            rest_checked(c, s, present(c, s), from as int, byte_index + payload_len + TAGLEN, room as int, match r { Ok(_) => None, Err(e) => Some(refusal(e).unwrap()) }),
            r matches Err(e) ==> refusal(e) is Some,
    {
        proof { reveal(HandshakeState::mid); reveal(rest_checked); }
        let ghost ts = present(c, s);
        proof { self.opens(c, s, s, ts); }
        let mut i = from;
        while i < self.message_patterns[self.pattern_position].len()
            invariant
                self.mid(c, s), !finished(c, s), ts == present(c, s), self.pattern_position == s.pos, s.pos < self.message_patterns@.len(),
                s.psks == psks_of(self.psks@), self.psks@.len() == 10, ts == tokens(self.message_patterns@[s.pos as int]@), from <= i <= ts.len(), message_shaped(ts),
                forall|k: int| from <= k < ts.len() ==> (needs_e(c, #[trigger] ts[k]) ==> s.e is Some) && !(ts[k] is E) && !(ts[k] is S),
                forall|k: int| from <= k < i ==> lacking(c, s, #[trigger] ts[k]) is None,
            decreases ts.len() - i,
        {
            proof { reveal(rest_checked); assert(ts[i as int] == token(self.message_patterns@[s.pos as int]@[i as int])); }
            match self.message_patterns[self.pattern_position][i] {
                Token::Psk(n) => if self.psks[usize::from(n)].is_none() {
                    return Err(StateProblem::MissingPsk.into());
                },
                Token::Dh(t) => {
                    self.dh(t, Ghost(c), Ghost(s))?;
                },
                _ => {},
            }
            i += 1;
        }
        proof { reveal(rest_checked); }
        let target_len = byte_index + payload_len + TAGLEN;
        if target_len > room || target_len > MAXMSGLEN {
            return Err(Error::Input);
        }
        Ok(())
    }

    /// Between two tokens: `text` is what is left of the message. `at` is the session before it.
    pub open spec fn reading(self, at: HandshakeState, m: Reading, i: int, text: Bytes) -> bool {
        &&& self.mid(m.c(), m.at(i).s) && self.kept(at, m.s()) && self.same_own(at) && m.stage(i) && text == m.at(i).text
        &&& self.busy(at, m.c(), m.at(i).s, last_of(m.ts(), i))
        &&& setup_ok(m.c()) && !finished(m.c(), m.s())
    }

    /// One token is read, or the message is refused.
    pub open spec fn read_on(self, from: HandshakeState, at: HandshakeState, m: Reading, i: int, r: Result<&[u8], Error>) -> bool {
        &&& self.message_patterns == from.message_patterns && self.pattern_position == from.pattern_position && self.same_own(at)
        &&& match r { Ok(rest) => self.reading(at, m, i + 1, rest@), Err(e) => self.unread(at, m.j0, m.message, m.room, e) }
    }

    /// What the code of a token asks of the fields.
    proof fn arrives(self, at: HandshakeState, m: Reading, i: int, text: Bytes)
        requires self.reading(at, m, i, text), i < m.ts().len(),
        ensures ({
            let c = m.c();
            let w = m.at(i);
            let t = m.ts()[i];
            let n0 = passed(w.s, t);
            &&& self.symmetricstate.stands(c, w.s) && self.symmetricstate.stands(c, n0) && w.s.n < 1000 && w.s.pos == m.s().pos && dh_ok(c.suite.dh)
            &&& self.symmetricstate.inner.has_key == keyed(w.s) && hash_ok(c.suite.hash) && self.symmetricstate.hasher.fns() == c.suite.hash
            &&& self.s.inner.fns() == c.suite.dh && self.e.inner.fns() == c.suite.dh && self.psks@.len() == 10 && w.s.psks == psks_of(self.psks@)
            &&& has_psk(self.params.handshake.modifiers.list@) == c.pattern.psk
            &&& knows(self.rs, w.s.rs, c.suite.dh.publen) && knows(self.re, w.s.re, c.suite.dh.publen)
            &&& self.pattern_position == m.s().pos && self.pattern_position < self.message_patterns@.len()
            &&& m.ts() == tokens(self.message_patterns@[m.s().pos as int]@)
            &&& needs_e(c, t) ==> w.s.e is Some
            &&& t matches noise::Token::Psk(n) ==> n < 10
            &&& unreadable(c, w, t) matches Some(x) ==> m.refused(x)
            &&& unreadable(c, w, t) is None ==> m.at(i + 1) == read_token(c, w, t) && m.stage(i + 1)
            &&& self.stopped_reading(at, c, m.s(), m.message) && 0 <= i
        }),
    {
        self.stops_reading(at, m, i);
        m.token(i);
        let c = m.c();
        let s = m.at(i).s;
        self.opens(c, m.s(), s, m.ts());
        self.symmetricstate.shows(c, s);
        self.symmetricstate.same(c, s, passed(s, m.ts()[i]));
        self.others(c, s);
    }

    /// The message's next token is "e". [port, T7] The arm of `_read_message`.
    #[verifier::spinoff_prover]
    fn read_e<'a>(&mut self, ptr: &'a [u8], pub_len: usize, Ghost(at): Ghost<HandshakeState>, Ghost(m): Ghost<Reading>, Ghost(i): Ghost<int>) -> (r: Result<&'a [u8], Error>)
        requires old(self).reading(at, m, i, ptr@), i < m.ts().len(), pub_len == m.c().suite.dh.publen, m.ts()[i] is E,
        ensures self.read_on(*old(self), at, m, i, r), r matches Ok(x) ==> x@.len() <= ptr@.len(),
    {
        let ghost c = m.c();
        let ghost s0 = m.s();
        let ghost w = m.at(i);
        let ghost y0 = *self;
        let ghost n0 = passed(w.s, m.ts()[i]);
        proof { self.arrives(at, m, i, ptr@); y0.symmetricstate.shows(c, w.s); }
        if ptr.len() < pub_len {
            proof { self.misses(at, m, Error::Input); }
            return Err(Error::Input);
        }
        self.re.inner[..pub_len].copy_from_slice(&ptr[..pub_len]); // [port, T5]
        let rest = &ptr[pub_len..];
        let ghost re = w.text.take(pub_len as int);
        let ghost n1 = State { re: Some(re), ..n0 };
        proof { assert(self.re.inner@.take(pub_len as int) =~= re); y0.symmetricstate.same(c, n0, n1); }
        self.symmetricstate.mix_hash(&self.re.inner[..pub_len], Ghost(c), Ghost(w.s.hashed)); // [port, T5]
        proof { self.symmetricstate.hashed(y0.symmetricstate, c, n1, re); }
        if self.params.handshake.is_psk() {
            self.symmetricstate.mix_key(&self.re.inner[..pub_len], Ghost(c), Ghost(session::mix_hash(n1, re))); // [port, T5]
        }
        self.re.enable();
        proof { self.learned(y0, at, c, s0, w.s, m.at(i + 1).s); }
        proof { self.busied(y0, at, c, w.s, m.at(i + 1).s, last_of(m.ts(), i), noise::Token::E); }
        Ok(rest)
    }

    /// The message's next token is "s". [port, T7] The arm of `_read_message`.
    #[verifier::spinoff_prover]
    fn read_s<'a>(&mut self, ptr: &'a [u8], pub_len: usize, Ghost(at): Ghost<HandshakeState>, Ghost(m): Ghost<Reading>, Ghost(i): Ghost<int>) -> (r: Result<&'a [u8], Error>)
        requires old(self).reading(at, m, i, ptr@), i < m.ts().len(), pub_len == m.c().suite.dh.publen, m.ts()[i] is S,
        ensures self.read_on(*old(self), at, m, i, r), r matches Ok(x) ==> x@.len() <= ptr@.len(),
    {
        let ghost c = m.c();
        let ghost s0 = m.s();
        let ghost w = m.at(i);
        let ghost y0 = *self;
        let ghost n0 = passed(w.s, m.ts()[i]);
        proof { self.arrives(at, m, i, ptr@); }
        let (data, rest) = if self.symmetricstate.has_key() {
            if ptr.len() < pub_len + TAGLEN {
                proof { self.misses(at, m, Error::Input); }
                return Err(Error::Input);
            }
            let temp = &ptr[..pub_len + TAGLEN];
            (temp, &ptr[pub_len + TAGLEN..])
        } else {
            if ptr.len() < pub_len {
                proof { self.misses(at, m, Error::Input); }
                return Err(Error::Input);
            }
            let temp = &ptr[..pub_len];
            (temp, &ptr[pub_len..])
        };
        proof { static_read(c, w); }
        match self.symmetricstate.decrypt_and_mix_hash(data, &mut self.rs.inner[..pub_len], Ghost(c), Ghost(n0)) { // [port, T4, T5]
            Ok(_) => {},
            Err(err) => {
                proof { self.still_stopped(y0, at, c, s0, Draw::Not, m.message); }
                proof { y0.symmetricstate.same(c, w.s, n0); self.spoilt(y0, at, c, s0, n0); self.misses(at, m, err); }
                return Err(err);
            },
        }
        self.rs.enable();
        proof {
            let n = m.at(i + 1).s;
            self.symmetricstate.same(c, decrypt_and_hash(n0, data@), n);
            assert(self.rs.inner@.take(pub_len as int) =~= n.rs.unwrap());
            self.learned(y0, at, c, s0, w.s, n);
            self.busied(y0, at, c, w.s, n, last_of(m.ts(), i), noise::Token::S);
        }
        Ok(rest)
    }

    /// Read a noise message from `message` and write the payload to the `payload` buffer.
    ///
    /// Returns the number of bytes written to `payload`.
    ///
    /// # Errors
    ///
    /// Will result in `Error::Decrypt` if the contents couldn't be decrypted and/or the
    /// authentication tag didn't verify.
    ///
    /// Will result in `StateProblem::Exhausted` if the max nonce count overflows.
    #[verifier::spinoff_prover]
    pub fn read_message(&mut self, message: &[u8], payload: &mut [u8], Tracked(j): Tracked<&mut Journal>) -> (r: Result<usize, Error>)
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()),
        ensures
            self.stands(j.setup(), j.state()), j.did(*old(j), j.last()), payload@.len() == old(payload)@.len(),
            j.last().call == (Call::Read { message: message@, room: old(payload)@.len() }), answers(r, payload@, j.last().answer),
            r is Err ==> self.unchanged(*old(self), old(j).state()), self.unsplit_since(*old(self), old(j).setup(), old(j).state()), self.same_own(*old(self)),
            r is Ok ==> self.settled(*old(self), j.setup(), old(j).state(), j.state()), r is Err ==> self.stopped_reading(*old(self), j.setup(), old(j).state(), message@),
            left_by_read(r, message@, payload@, old(payload)@, left_of_message(old(j).setup(), old(j).state(), message@, old(payload)@),
                payload_due(old(j).setup(), old(j).state(), message@, old(payload)@)),
    {
        hide(HandshakeState::stands);
        let ghost c = j.setup();
        let ghost s = j.state();
        proof { self.starts(c, s); }
        let checkpoint = self.checkpoint();
        match self._read_message(message, payload, Ghost(*j)) {
            Ok(res) => {
                let ghost y0 = *self;
                proof { self.read_last(*j, message@, payload@, res); }
                self.pattern_position += 1;
                self.my_turn = true;
                proof { self.read_done(y0, j, message@, payload@, res); self.still_settled(y0, *old(self), c, s, j.state()); }
                Ok(res)
            },
            Err(err) => {
                let ghost y1 = *self;
                proof { reveal(HandshakeState::unread); }
                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));
                proof { self.still_stopped(y1, *old(self), c, s, Draw::Not, message@); }
                proof { j.whole(read_refusal(message@, payload@.len(), refusal(err).unwrap())); }
                Err(err)
            },
        }
    }

    #[verifier::spinoff_prover]
    fn _read_message(&mut self, message: &[u8], payload: &mut [u8], Ghost(j): Ghost<Journal>) -> (r: Result<usize, Error>)
        requires old(self).stands(j.setup(), j.state()),
        ensures
            payload@.len() == old(payload)@.len(),
            left_by_read(r, message@, payload@, old(payload)@, left_of_message(j.setup(), j.state(), message@, old(payload)@), payload_due(j.setup(), j.state(), message@, old(payload)@)),
            self.same_own(*old(self)),
            match r {
                Ok(len) => self.got(j, message@, payload@, len) && self.unsplit_since(*old(self), j.setup(), j.state()) && self.settled(*old(self), j.setup(), j.state(), after_read(j.setup(), j.state(), message@)),
                Err(e) => self.unread(*old(self), j, message@, payload@.len(), e),
            },
    {
        let ghost m = Reading { j0: j, message: message@, room: payload@.len() };
        let ghost c = m.c();
        let ghost s0 = m.s();
        let ghost ts = m.ts();
        proof { self.starts(c, s0); }
        if message.len() > MAXMSGLEN {
            proof { m.not_now(Refusal::Input); self.misses(*self, m, Error::Input); }
            return Err(Error::Input);
        } else if self.my_turn {
            proof { m.not_now(Refusal::NotTurnToRead); self.misses(*self, m, Error::State(StateProblem::NotTurnToRead)); }
            return Err(StateProblem::NotTurnToRead.into());
        } else if self.pattern_position >= self.message_patterns.len() {
            proof { m.not_now(Refusal::HandshakeAlreadyFinished); self.misses(*self, m, Error::State(StateProblem::HandshakeAlreadyFinished)); }
            return Err(StateProblem::HandshakeAlreadyFinished.into());
        }
        let last = self.pattern_position == (self.message_patterns.len() - 1);
        proof { m.opened(); self.opens(c, s0, s0, ts); }

        let pub_len = self.e.inner.pub_len(); // [port, T5]
        let mut ptr = message;
        let mut i = 0; // [port, T2]
        while i < self.message_patterns[self.pattern_position].len() // [port, T2]
            invariant
                m == (Reading { j0: j, message: message@, room: old(payload)@.len() }), c == m.c(), s0 == m.s(), ts == m.ts(), payload@.len() == m.room,
                !finished(c, s0), self.pattern_position == s0.pos, s0.pos < self.message_patterns@.len(), ts == tokens(self.message_patterns@[s0.pos as int]@),
                self.message_patterns == old(self).message_patterns, setup_ok(c), pub_len == c.suite.dh.publen, m.turn(),
                i <= ts.len(), self.mid(c, m.at(i as int).s), self.kept(*old(self), s0), self.same_own(*old(self)), m.stage(i as int), ptr@ == m.at(i as int).text,
                self.busy(*old(self), c, m.at(i as int).s, last_of(ts, i as int)),
                ptr@.len() <= message@.len(), payload@ == old(payload)@,
            decreases ts.len() - i,
        {
            let ghost w = m.at(i as int);
            let ghost y0 = *self;
            let ghost n0 = passed(w.s, ts[i as int]);
            proof {
                self.arrives(*old(self), m, i as int, ptr@);
                assert(ts[i as int] == token(self.message_patterns@[s0.pos as int]@[i as int]));
            }
            match self.message_patterns[self.pattern_position][i] { // [port, T2]
                Token::E => {
                    ptr = self.read_e(ptr, pub_len, Ghost(*old(self)), Ghost(m), Ghost(i as int))?; // [port, T7]
                },
                Token::S => {
                    ptr = self.read_s(ptr, pub_len, Ghost(*old(self)), Ghost(m), Ghost(i as int))?; // [port, T7]
                },
                Token::Psk(n) => match self.psks[usize::from(n)] {
                    Some(psk) => {
                        self.symmetricstate.mix_key_and_hash(&psk, Ghost(c), Ghost(n0));
                        proof { self.learned(y0, *old(self), c, s0, w.s, m.at(i + 1).s); }
                        proof { self.busied(y0, *old(self), c, w.s, m.at(i + 1).s, last_of(ts, i as int), ts[i as int]); }
                    },
                    None => {
                        proof { self.misses(*old(self), m, Error::State(StateProblem::MissingPsk)); }
                        return Err(StateProblem::MissingPsk.into());
                    },
                },
                Token::Dh(t) => {
                    let dh_out = match self.dh(t, Ghost(c), Ghost(w.s)) { // [port, T4]
                        Ok(dh_out) => dh_out,
                        Err(err) => {
                            proof { self.misses(*old(self), m, err); }
                            return Err(err);
                        },
                    };
                    self.symmetricstate.mix_key(&dh_out[..self.dh_len()], Ghost(c), Ghost(n0));
                    proof { self.learned(y0, *old(self), c, s0, w.s, m.at(i + 1).s); }
                    proof { self.busied(y0, *old(self), c, w.s, m.at(i + 1).s, last_of(ts, i as int), ts[i as int]); }
                },
            }
            i += 1; // [port, T2]
        }

        let ghost w = m.at(ts.len() as int);
        let ghost x = decrypt_and_hash(w.s, w.text);
        let ghost y0 = *self;
        proof { m.at_end(); self.opens(c, s0, w.s, ts); self.others(c, w.s); self.unsplit(*old(self), c, s0); reveal(payload_due); }
        proof { self.stops_reading(*old(self), m, ts.len() as int); }
        match self.symmetricstate.decrypt_and_mix_hash(ptr, payload, Ghost(c), Ghost(w.s)) { // [port, T4]
            Ok(_) => {},
            Err(err) => {
                proof { self.spoilt(y0, *old(self), c, s0, w.s); self.misses(*old(self), m, err); }
                return Err(err);
            },
        }
        proof { self.learned(y0, *old(self), c, s0, w.s, x); }
        let ghost y2 = *self;
        if last {
            self.symmetricstate.split(&mut self.cipherstates.0, &mut self.cipherstates.1, Ghost(c), Ghost(x));
            proof { self.filled(y2, c, x); }
        }
        proof { self.symmetricstate.shows(c, x); }
        proof { self.settles(y0, *old(self), c, s0, w.s, last_of(ts, ts.len() as int), x, after_read(c, s0, message@)); }
        let payload_len = ptr.len() - if self.symmetricstate.has_key() { TAGLEN } else { 0 };
        proof { self.reads(*old(self), y2, m, payload@, payload_len); }
        Ok(payload_len)
    }

    /// Set the preshared key at the specified location. It is up to the caller
    /// to correctly set the location based on the specified handshake - Snow
    /// won't stop you from placing a PSK in an unused slot.
    ///
    /// # Errors
    ///
    /// Will result in `Error::Input` if the PSK is not the right length or the location is out of bounds.
    pub fn set_psk(&mut self, location: usize, key: &[u8], Tracked(j): Tracked<&mut Journal>) -> (r: Result<(), Error>)
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()),
        ensures
            self.stands(j.setup(), j.state()), j.did(*old(j), j.last()), j.last().call == (Call::SetPsk { at: location as nat, psk: key@ }),
            *self == (HandshakeState { psks: self.psks, ..*old(self) }), r is Err ==> *self == *old(self),
            match r { Ok(_) => j.last().answer is Done, Err(e) => refusal(e) is Some && j.last().answer == Answer::Refused(refusal(e).unwrap()) },
    {
        proof { self.has_places(j.setup(), j.state()); }
        if key.len() != PSKLEN || self.psks.len() <= location {
            proof { j.whole(Event { call: Call::SetPsk { at: location as nat, psk: key@ }, draw: Draw::Not, answer: Answer::Refused(Refusal::Input) }); }
            return Err(Error::Input);
        }

        let mut new_psk = [0_u8; PSKLEN];
        new_psk.copy_from_slice(key);
        self.psks[location] = Some(new_psk);

        proof { assert(new_psk@ =~= key@); self.placed(*old(self), j, location as int, new_psk); }
        Ok(())
    }

    /// Get the remote party's static public key, if available.
    ///
    /// Note: will return `None` if either the chosen Noise pattern
    /// doesn't necessitate a remote static key, *or* if the remote
    /// static key is not yet known (as can be the case in the `XX`
    /// pattern, for example).
    pub fn get_remote_static(&self, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>) -> (r: Option<&[u8]>)
        requires self.stands(c, s),
        ensures match r { Some(k) => s.rs == Some(k@), None => s.rs is None },
    {
        proof { reveal(HandshakeState::mid); }
        match self.rs.get() { // [port, T4]
            Some(rs) => Some(&rs[..self.s.inner.pub_len()]), // [port, T5]
            None => None,
        }
    }

    /// Get the handshake hash.
    ///
    /// Returns a slice of length `Hasher.hash_len()` (i.e. HASHLEN for the chosen Hash function).
    pub fn get_handshake_hash(&self, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>) -> (r: &[u8])
        requires self.stands(c, s),
        ensures r@ == handshake_hash(c, s),
    {
        proof { reveal(HandshakeState::mid); }
        self.symmetricstate.handshake_hash(Ghost(c), Ghost(s))
    }

    /// Check if the handshake is finished and `into_transport_mode()` can now be called.
    pub fn is_handshake_finished(&self) -> (r: bool)
        ensures forall|c: Setup, s: State| #[trigger] self.stands(c, s) ==> r == finished(c, s),
    {
        proof { reveal(HandshakeState::mid); }
        self.pattern_position == self.message_patterns.len()
    }

    /// Check whether it is our turn to send in the handshake state machine
    pub fn is_my_turn(&self) -> (r: bool)
        ensures r == self.my_turn,
    {
        self.my_turn
    }

    /// Convert this `HandshakeState` into a `TransportState` with an internally stored nonce.
    ///
    /// # Errors
    /// A `State(StateProblem)` variant will be returned for various issues in the building of a
    /// usable `TransportState`. See `StateProblem` for further details.
    pub fn into_transport_mode(self, Tracked(j): Tracked<&mut Journal>) -> (r: Result<TransportState, Error>)
        requires old(j).inv(), self.stands(old(j).setup(), old(j).state()),
        ensures
            match r {
                Ok(t) => t.stands(j.setup(), j.state()) && t.made_of(self) && j.did(*old(j), call(Call::IntoTransport, Answer::Done)),
                Err(e) => refusal(e) is Some && j.did(*old(j), call(Call::IntoTransport, Answer::Refused(refusal(e).unwrap()))),
            },
    {
        TransportState::try_from(self, Tracked(j)) // [port, T6]
    }

    /// Convert this `HandshakeState` into a `StatelessTransportState` without an internally stored nonce.
    ///
    /// # Errors
    /// A `State(StateProblem)` variant will be returned for various issues in the building of a
    /// usable `StatelessTransportState`. See `StateProblem` for further details.
    pub fn into_stateless_transport_mode(self, Tracked(j): Tracked<&mut Journal>) -> (r: Result<StatelessTransportState, Error>)
        requires old(j).inv(), self.stands(old(j).setup(), old(j).state()),
        ensures
            match r {
                Ok(t) => t.stands(j.setup(), j.state()) && t.made_of(self) && j.did(*old(j), call(Call::IntoStateless, Answer::Done)),
                Err(e) => refusal(e) is Some && j.did(*old(j), call(Call::IntoStateless, Answer::Refused(refusal(e).unwrap()))),
            },
    {
        StatelessTransportState::try_from(self, Tracked(j)) // [port, T6]
    }

    fn checkpoint(&self) -> (r: HandshakeCheckpoint) // [port, T6]
        ensures
            r.rs == self.rs, r.re == self.re,
            r.symmetric_state.inner == self.symmetricstate.inner, r.symmetric_state.cipher_n == self.symmetricstate.cipherstate.n,
    {
        HandshakeCheckpoint {
            rs: self.rs,
            re: self.re,
            symmetric_state: self.symmetricstate.checkpoint(),
        }
    }

    /// Back to the state in which the checkpoint was taken, after a message that failed.
    fn restore(&mut self, checkpoint: HandshakeCheckpoint, Ghost(at): Ghost<HandshakeState>, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>) // [port, T6]
        requires
            at.stands(c, s), old(self).kept(at, s), checkpoint.rs == at.rs, checkpoint.re == at.re,
            checkpoint.symmetric_state.inner == at.symmetricstate.inner, checkpoint.symmetric_state.cipher_n == at.symmetricstate.cipherstate.n,
        ensures
            self.stands(c, s), self.unchanged(at, s), self.e == old(self).e, self.rng == old(self).rng,
            self.symmetricstate.hasher == old(self).symmetricstate.hasher, !keyed(s) ==> self.symmetricstate.cipherstate == old(self).symmetricstate.cipherstate,
    {
        proof { reveal(HandshakeState::mid); reveal(HandshakeState::kept); at.symmetricstate.shows(c, s); }
        self.rs = checkpoint.rs;
        self.re = checkpoint.re;
        self.symmetricstate.restore(checkpoint.symmetric_state, Ghost(c), Ghost(at.symmetricstate), Ghost(s));
    }
}

// ---- a message in progress ----

/// Which fields of the state a token leaves alone.
proof fn step_keeps(c: Setup, w: Walk, t: noise::Token, e: Pair)
    ensures ({
        let n = write_token(c, w, t, e).s;
        n.rs == w.s.rs && n.re == w.s.re && n.psks == w.s.psks && n.pos == w.s.pos && n.e == (if t is E { Some(e) } else { w.s.e })
    }),
{
}

} // verus!
