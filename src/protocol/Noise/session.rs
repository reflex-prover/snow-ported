//! One party of a Noise session: its state, and what each call of the application does to it. The transitions are functions of the
//! call; what the model leaves open is which ephemeral key is drawn, and which of several true reasons a refused call is given.
use vstd::prelude::*;
use vstd::resource::Loc;
use crate::protocol::ghost_log_core::{is_behavior, Entry, LogProtocol};
use crate::protocol::ghost_log_local::LocalInv;
use super::crypto::*;
use super::ledger::Source;
use super::pattern::{Handshake, Token};
use super::schedule::*;

verus! {

/// What Initialize() is given (section 5.3), and the functions the protocol is instantiated with.
pub struct Setup {
    pub suite: Suite,
    /// The protocol name (section 8).
    pub name: Bytes,
    pub prologue: Bytes,
    pub pattern: Handshake,
    pub initiator: bool,
    pub s: Option<Pair>,
    pub rs: Option<Bytes>,
    /// An ephemeral key given instead of a drawn one, for tests.
    pub fixed_e: Option<Pair>,
    /// The pre-shared keys, by the number of the psk modifier.
    pub psks: Seq<Option<Bytes>>,
    /// The random number generator that ephemeral keys are drawn from.
    pub rng: Source,
    /// The ledger in which the host writes what it does for the session.
    pub ledger: Loc,
}

pub enum Phase {
    /// Before Initialize().
    New,
    Handshake,
    /// Each party counts the messages of each direction.
    Transport,
    /// The application gives the nonce of each message (section 11.4).
    Stateless,
    /// The application asked for the transport phase too early, and the session is gone.
    Gone,
}

/// One direction after Split().
pub struct Channel {
    pub key: Key,
    pub n: nat,
}

pub struct State {
    pub phase: Phase,
    /// The handshake messages sent and received so far: how much of the pattern is done.
    pub pos: nat,
    /// The tokens processed, in order.
    pub trail: Seq<Token>,
    /// What MixHash() was called with, in order.
    pub hashed: Seq<Bytes>,
    /// What MixKey() and MixKeyAndHash() were called with, in order.
    pub mixed: Seq<Mix>,
    /// The messages encrypted and decrypted under the present handshake key.
    pub n: nat,
    /// The ephemeral key pair, once it is part of a message that was sent.
    pub e: Option<Pair>,
    /// The other party's public keys, once known.
    pub rs: Option<Bytes>,
    pub re: Option<Bytes>,
    pub psks: Seq<Option<Bytes>>,
    /// What Split() returned: initiator to responder, and responder to initiator.
    pub channels: Option<(Channel, Channel)>,
    /// Every use this party made of ENCRYPT.
    pub sealed: Seq<Seal>,
    /// The keys the application installed itself.
    pub installed: Seq<Bytes>,
    /// The nonces the application gave for sending, since the key for sending last changed.
    pub given: Seq<nat>,
    /// The application installed a key a second time, or gave a nonce for sending a second time under one key.
    pub careless: bool,
}

/// One call of the application. `room` is the size of the buffer it gives for the result.
pub enum Call {
    /// Initialize().
    Start,
    /// WriteMessage() and ReadMessage().
    Write { payload: Bytes, room: nat },
    Read { message: Bytes, room: nat },
    /// A pre-shared key given during the handshake.
    SetPsk { at: nat, psk: Bytes },
    /// The handshake is over: take the two directions, with or without counters.
    IntoTransport,
    IntoStateless,
    /// EncryptWithAd() and DecryptWithAd() on the direction for sending or receiving. `nonce`: in the stateless mode.
    Send { nonce: Option<nat>, ad: Bytes, payload: Bytes, room: nat },
    Receive { nonce: Option<nat>, ad: Bytes, message: Bytes, room: nat },
    /// Rekey() on the direction for sending or receiving.
    RekeySending,
    RekeyReceiving,
    /// A new key chosen by the application, for one of the two directions.
    Install { way: Way, key: Bytes },
    /// SetNonce() on the direction for receiving.
    SetReceivingNonce(nat),
}

/// Why a call is refused.
pub enum Refusal {
    NotTurnToWrite, NotTurnToRead, HandshakeAlreadyFinished, HandshakeNotFinished, OneWay,
    MissingKeyMaterial, MissingPsk, Exhausted, Input, Dh, Decrypt, Rng,
}

pub enum Answer {
    Done,
    /// The message written, or the payload read.
    Octets(Bytes),
    Refused(Refusal),
}

/// GENERATE_KEYPAIR() during a call: not called, failed, or this pair.
pub enum Draw { Not, Failed, Pair(Pair) }

pub struct Event {
    pub call: Call,
    pub draw: Draw,
    pub answer: Answer,
}

// ---- the handshake, token by token (section 5.3) ----

pub open spec fn mix_hash(s: State, data: Bytes) -> State { State { hashed: s.hashed.push(data), ..s } }

pub open spec fn mix_key(s: State, ikm: Bytes) -> State { State { mixed: s.mixed.push(Mix::Key(ikm)), n: 0, ..s } }

pub open spec fn mix_key_and_hash(c: Setup, s: State, ikm: Bytes) -> State {
    let temp_h = hkdf(c.suite.hash, chain(c.suite.hash, c.name, s.mixed), ikm).1;
    State { hashed: s.hashed.push(temp_h), mixed: s.mixed.push(Mix::KeyAndHash(ikm)), n: 0, ..s }
}

/// HasKey().
pub open spec fn keyed(s: State) -> bool { s.mixed.len() > 0 }

/// GetHandshakeHash().
pub open spec fn handshake_hash(c: Setup, s: State) -> Bytes { digest(c.suite.hash, c.name, s.hashed) }

/// The next use of ENCRYPT in the handshake.
pub open spec fn next_seal(c: Setup, s: State, plain: Bytes) -> Seal {
    Seal { key: Key::Handshake(s.mixed), nonce: s.n, ad: handshake_hash(c, s), plain }
}

/// What EncryptAndHash(plaintext) returns, and the state after it.
pub open spec fn sealed_text(c: Setup, s: State, plain: Bytes) -> Bytes {
    if keyed(s) { ciphertext(c.suite, c.name, next_seal(c, s, plain)) } else { plain }
}

pub open spec fn encrypt_and_hash(c: Setup, s: State, plain: Bytes) -> State {
    let t = mix_hash(s, sealed_text(c, s, plain));
    if keyed(s) { State { n: s.n + 1, sealed: s.sealed.push(next_seal(c, s, plain)), ..t } } else { t }
}

/// What DecryptAndHash(ciphertext) returns, and the state after it.
pub open spec fn opened_text(c: Setup, s: State, text: Bytes) -> Option<Bytes> {
    if keyed(s) { (c.suite.cipher.decrypt)(key_octets(c.suite, c.name, Key::Handshake(s.mixed)), s.n, handshake_hash(c, s), text) } else { Some(text) }
}

pub open spec fn decrypt_and_hash(s: State, text: Bytes) -> State {
    let t = mix_hash(s, text);
    if keyed(s) { State { n: s.n + 1, ..t } } else { t }
}

/// DH() for the token `t`: which private key and which public key ("For ee: DH(e, re). For es: DH(e, rs) if initiator, DH(s, re)
/// if responder. For se: DH(s, re) if initiator, DH(e, rs) if responder. For ss: DH(s, rs)").
pub open spec fn dh_keys(c: Setup, s: State, t: Token) -> (Option<Pair>, Option<Bytes>) {
    match t {
        Token::Ee => (s.e, s.re),
        Token::Es => if c.initiator { (s.e, s.rs) } else { (c.s, s.re) },
        Token::Se => if c.initiator { (c.s, s.re) } else { (s.e, s.rs) },
        _ => (c.s, s.rs),
    }
}

pub open spec fn dh_output(c: Setup, s: State, t: Token) -> Option<Bytes> {
    let (k, p) = dh_keys(c, s, t);
    (c.suite.dh.dh)(k.unwrap().private, p.unwrap())
}

/// Why the token cannot be processed, whatever the message: the first reason that holds.
pub open spec fn lacking(c: Setup, s: State, t: Token) -> Option<Refusal> {
    match t {
        Token::E | Token::S => None,
        Token::Psk(i) => if s.psks[i as int] is None { Some(Refusal::MissingPsk) } else { None },
        _ => {
            let (k, p) = dh_keys(c, s, t);
            if k is None || p is None { Some(Refusal::MissingKeyMaterial) } else if dh_output(c, s, t) is None { Some(Refusal::Dh) } else { None }
        },
    }
}

/// The tokens that both parties process in the same way: "ee", "es", "se", "ss" and "psk".
pub open spec fn mix(c: Setup, s: State, t: Token) -> State {
    match t { Token::Psk(i) => mix_key_and_hash(c, s, s.psks[i as int].unwrap()), _ => mix_key(s, dh_output(c, s, t).unwrap()) }
}

/// An ephemeral public key is hashed, and in a PSK handshake mixed into the key too (section 9.2).
pub open spec fn mix_ephemeral(c: Setup, s: State, public: Bytes) -> State {
    if c.pattern.psk { mix_key(mix_hash(s, public), public) } else { mix_hash(s, public) }
}

/// A party in the middle of a message: `text` is what it has written so far, or what it has still to read.
pub struct Walk {
    pub s: State,
    pub text: Bytes,
}

pub open spec fn passed(s: State, t: Token) -> State { State { trail: s.trail.push(t), ..s } }

/// WriteMessage() at one token, with the ephemeral key pair `e`.
pub open spec fn write_token(c: Setup, w: Walk, t: Token, e: Pair) -> Walk {
    let s = passed(w.s, t);
    match t {
        Token::E => Walk { s: mix_ephemeral(c, State { e: Some(e), ..s }, e.public), text: w.text + e.public },
        Token::S => Walk { s: encrypt_and_hash(c, s, c.s.unwrap().public), text: w.text + sealed_text(c, s, c.s.unwrap().public) },
        _ => Walk { s: mix(c, s, t), text: w.text },
    }
}

pub open spec fn write_tokens(c: Setup, w: Walk, ts: Seq<Token>, e: Pair) -> Walk
    decreases ts.len(),
{
    if ts.len() == 0 { w } else { write_token(c, write_tokens(c, w, ts.drop_last(), e), ts.last(), e) }
}

/// Why the tokens cannot be written, if they cannot: at the first of them where something is missing.
pub open spec fn write_fault(c: Setup, w: Walk, ts: Seq<Token>, e: Pair) -> Option<Refusal>
    decreases ts.len(),
{
    if ts.len() == 0 { None } else {
        match write_fault(c, w, ts.drop_last(), e) {
            Some(x) => Some(x),
            None => if ts.last() is S && c.s is None { Some(Refusal::MissingKeyMaterial) } else { lacking(c, write_tokens(c, w, ts.drop_last(), e).s, ts.last()) },
        }
    }
}

/// How much of a message an encoded static key is: "the next DHLEN + 16 bytes of the message if HasKey() == True, or the next
/// DHLEN bytes otherwise".
pub open spec fn static_size(c: Setup, s: State) -> nat { c.suite.dh.publen + if keyed(s) { taglen() } else { 0 } }

/// ReadMessage() at one token.
pub open spec fn read_token(c: Setup, w: Walk, t: Token) -> Walk {
    let s = passed(w.s, t);
    match t {
        Token::E => {
            let re = w.text.take(c.suite.dh.publen as int);
            Walk { s: mix_ephemeral(c, State { re: Some(re), ..s }, re), text: w.text.skip(c.suite.dh.publen as int) }
        },
        Token::S => {
            let temp = w.text.take(static_size(c, s) as int);
            Walk { s: State { rs: opened_text(c, s, temp), ..decrypt_and_hash(s, temp) }, text: w.text.skip(static_size(c, s) as int) }
        },
        _ => Walk { s: mix(c, s, t), text: w.text },
    }
}

pub open spec fn read_tokens(c: Setup, w: Walk, ts: Seq<Token>) -> Walk
    decreases ts.len(),
{
    if ts.len() == 0 { w } else { read_token(c, read_tokens(c, w, ts.drop_last()), ts.last()) }
}

/// Why a token cannot be read: the message is too short, the static key does not authenticate, or something is missing.
pub open spec fn unreadable(c: Setup, w: Walk, t: Token) -> Option<Refusal> {
    match t {
        Token::E => if w.text.len() < c.suite.dh.publen { Some(Refusal::Input) } else { None },
        Token::S => if w.text.len() < static_size(c, w.s) { Some(Refusal::Input) }
            else if opened_text(c, w.s, w.text.take(static_size(c, w.s) as int)) is None { Some(Refusal::Decrypt) }
            else { None },
        _ => lacking(c, w.s, t),
    }
}

pub open spec fn read_fault(c: Setup, w: Walk, ts: Seq<Token>) -> Option<Refusal>
    decreases ts.len(),
{
    if ts.len() == 0 { None } else {
        match read_fault(c, w, ts.drop_last()) {
            Some(x) => Some(x),
            None => unreadable(c, read_tokens(c, w, ts.drop_last()), ts.last()),
        }
    }
}

// ---- whole messages ----

/// The messages of the pattern alternate, and the initiator sends the first (section 7.1).
pub open spec fn my_turn(c: Setup, s: State) -> bool { (s.pos % 2 == 0) == c.initiator }

pub open spec fn finished(c: Setup, s: State) -> bool { s.pos >= c.pattern.messages.len() }

/// The tokens of the next message.
pub open spec fn present(c: Setup, s: State) -> Seq<Token> { c.pattern.messages[s.pos as int] }

/// There is a cipher key after these tokens.
pub open spec fn keyed_after(c: Setup, start: bool, ts: Seq<Token>) -> bool
    decreases ts.len(),
{
    if ts.len() == 0 { start } else {
        keyed_after(c, start, ts.drop_last()) || match ts.last() { Token::E => c.pattern.psk, Token::S => false, _ => true }
    }
}

/// The octets that these tokens add to a message.
pub open spec fn tokens_size(c: Setup, start: bool, ts: Seq<Token>) -> nat
    decreases ts.len(),
{
    if ts.len() == 0 { 0 } else {
        tokens_size(c, start, ts.drop_last()) + match ts.last() {
            Token::E => c.suite.dh.publen,
            Token::S => c.suite.dh.publen + if keyed_after(c, start, ts.drop_last()) { taglen() } else { 0 },
            _ => 0,
        }
    }
}

/// The size of the next message with this payload.
pub open spec fn message_size(c: Setup, s: State, payload: nat) -> nat {
    tokens_size(c, keyed(s), present(c, s)) + payload + if keyed_after(c, keyed(s), present(c, s)) { taglen() } else { 0 }
}

/// Split(): two keys, each with the nonce zero.
pub open spec fn split(s: State) -> (Channel, Channel) {
    (Channel { key: Key::Transport(s.mixed, Way::ToResponder), n: 0 }, Channel { key: Key::Transport(s.mixed, Way::ToInitiator), n: 0 })
}

/// A message is done: "If there are no more message patterns returns two new CipherState objects by calling Split()".
pub open spec fn message_done(c: Setup, s: State) -> State {
    State { pos: s.pos + 1, channels: if s.pos + 1 == c.pattern.messages.len() { Some(split(s)) } else { None }, ..s }
}

/// The ephemeral key pair of a call.
pub open spec fn ephemeral(c: Setup, d: Draw) -> Pair {
    match c.fixed_e { Some(p) => p, None => d->Pair_0 }
}

pub open spec fn write_walk(c: Setup, s: State, d: Draw) -> Walk {
    write_tokens(c, Walk { s, text: Seq::empty() }, present(c, s), ephemeral(c, d))
}

pub open spec fn written(c: Setup, s: State, payload: Bytes, d: Draw) -> Bytes {
    let w = write_walk(c, s, d);
    w.text + sealed_text(c, w.s, payload)
}

pub open spec fn after_write(c: Setup, s: State, payload: Bytes, d: Draw) -> State {
    message_done(c, encrypt_and_hash(c, write_walk(c, s, d).s, payload))
}

pub open spec fn read_walk(c: Setup, s: State, message: Bytes) -> Walk {
    read_tokens(c, Walk { s, text: message }, present(c, s))
}

pub open spec fn payload_of(c: Setup, s: State, message: Bytes) -> Option<Bytes> {
    let w = read_walk(c, s, message);
    opened_text(c, w.s, w.text)
}

pub open spec fn after_read(c: Setup, s: State, message: Bytes) -> State {
    let w = read_walk(c, s, message);
    message_done(c, decrypt_and_hash(w.s, w.text))
}

/// Reasons not to write a message. The size counts even when it is found out before the tokens are processed. Out of turn there is no
/// message of this party, and what is wrong with the other party's is no reason.
pub open spec fn no_write(c: Setup, s: State, payload: Bytes, room: nat, d: Draw, x: Refusal) -> bool {
    match x {
        Refusal::NotTurnToWrite => !my_turn(c, s),
        Refusal::HandshakeAlreadyFinished => finished(c, s),
        Refusal::Input => my_turn(c, s) && !finished(c, s) && (message_size(c, s, payload.len()) > room || message_size(c, s, payload.len()) > maxmsglen()),
        Refusal::Rng => d is Failed,
        _ => my_turn(c, s) && !finished(c, s) && write_fault(c, Walk { s, text: Seq::empty() }, present(c, s), ephemeral(c, d)) == Some(x),
    }
}

/// Reasons not to read a message. In this party's turn there is none to read, and only its length can speak against it.
pub open spec fn no_read(c: Setup, s: State, message: Bytes, room: nat, x: Refusal) -> bool {
    let due = !my_turn(c, s) && !finished(c, s);
    let fault = read_fault(c, Walk { s, text: message }, present(c, s));
    match x {
        Refusal::NotTurnToRead => my_turn(c, s),
        Refusal::HandshakeAlreadyFinished => finished(c, s),
        Refusal::Input => message.len() > maxmsglen() || due && fault == Some(x),
        Refusal::Decrypt => due && (fault == Some(x) || fault is None && match payload_of(c, s, message) { Some(p) => p.len() > room, None => true }),
        _ => due && fault == Some(x),
    }
}

// ---- after the handshake (section 5.1) ----

/// The direction for sending is the initiator's or the responder's.
pub open spec fn sending(c: Setup, s: State) -> Channel {
    if c.initiator { s.channels.unwrap().0 } else { s.channels.unwrap().1 }
}

pub open spec fn receiving(c: Setup, s: State) -> Channel {
    if c.initiator { s.channels.unwrap().1 } else { s.channels.unwrap().0 }
}

pub open spec fn with_sending(c: Setup, s: State, x: Channel) -> State {
    let (a, b) = s.channels.unwrap();
    State { channels: Some(if c.initiator { (x, b) } else { (a, x) }), ..s }
}

pub open spec fn with_receiving(c: Setup, s: State, x: Channel) -> State {
    let (a, b) = s.channels.unwrap();
    State { channels: Some(if c.initiator { (a, x) } else { (x, b) }), ..s }
}

/// The nonce of a message: the application's, or the direction's own count.
pub open spec fn nonce_of(x: Channel, nonce: Option<nat>) -> nat { match nonce { Some(n) => n, None => x.n } }

pub open spec fn transport_seal(c: Setup, s: State, nonce: Option<nat>, ad: Bytes, payload: Bytes) -> Seal {
    Seal { key: sending(c, s).key, nonce: nonce_of(sending(c, s), nonce), ad, plain: payload }
}

pub open spec fn after_send(c: Setup, s: State, nonce: Option<nat>, ad: Bytes, payload: Bytes) -> State {
    let t = State { sealed: s.sealed.push(transport_seal(c, s, nonce, ad, payload)), ..s };
    match nonce {
        Some(n) => State { given: s.given.push(n), careless: s.careless || s.given.contains(n), ..t },
        None => with_sending(c, t, Channel { n: sending(c, s).n + 1, ..sending(c, s) }),
    }
}

pub open spec fn received_text(c: Setup, s: State, nonce: Option<nat>, ad: Bytes, message: Bytes) -> Option<Bytes> {
    let x = receiving(c, s);
    (c.suite.cipher.decrypt)(key_octets(c.suite, c.name, x.key), nonce_of(x, nonce), ad, message)
}

pub open spec fn after_receive(c: Setup, s: State, nonce: Option<nat>) -> State {
    if nonce is Some { s } else { with_receiving(c, s, Channel { n: receiving(c, s).n + 1, ..receiving(c, s) }) }
}

/// Section 7.4: "the recipient must not send any messages using it". Section 5.1: 2^64-1 is reserved. Who must not send has no
/// message, so nothing else is a reason then.
pub open spec fn no_send(c: Setup, s: State, nonce: Option<nat>, payload: Bytes, room: nat, x: Refusal) -> bool {
    let wrong_way = c.pattern.oneway && !c.initiator;
    match x {
        Refusal::OneWay => wrong_way,
        Refusal::Input => !wrong_way && (payload.len() + taglen() > room || payload.len() + taglen() > maxmsglen()),
        Refusal::Exhausted => !wrong_way && nonce_of(sending(c, s), nonce) >= maxnonce(),
        _ => false,
    }
}

/// For the one who only sends, no more than the length of a message can speak against it.
pub open spec fn no_receive(c: Setup, s: State, nonce: Option<nat>, ad: Bytes, message: Bytes, room: nat, x: Refusal) -> bool {
    let wrong_way = c.pattern.oneway && c.initiator;
    match x {
        Refusal::OneWay => wrong_way,
        Refusal::Input => message.len() > maxmsglen(),
        Refusal::Exhausted => !wrong_way && nonce_of(receiving(c, s), nonce) >= maxnonce(),
        Refusal::Decrypt => !wrong_way && match received_text(c, s, nonce, ad, message) { Some(p) => p.len() > room, None => true },
        _ => false,
    }
}

/// Rekey(): ENCRYPT is used with the reserved nonce. The count goes on (section 11.3).
pub open spec fn rekey_seal(k: Key) -> Seal { Seal { key: k, nonce: maxnonce(), ad: Seq::empty(), plain: zeros(keylen()) } }

pub open spec fn rekeyed(x: Channel) -> Channel { Channel { key: Key::Rekeyed(Box::new(x.key)), n: x.n } }

pub open spec fn after_rekey_sending(c: Setup, s: State) -> State {
    with_sending(c, State { sealed: s.sealed.push(rekey_seal(sending(c, s).key)), given: Seq::empty(), ..s }, rekeyed(sending(c, s)))
}

pub open spec fn after_rekey_receiving(c: Setup, s: State) -> State {
    with_receiving(c, State { sealed: s.sealed.push(rekey_seal(receiving(c, s).key)), ..s }, rekeyed(receiving(c, s)))
}

/// A key chosen by the application takes the place of the key of one direction. The count goes on.
pub open spec fn installed(c: Setup, s: State, way: Way, k: Bytes) -> State {
    let (a, b) = s.channels.unwrap();
    State {
        channels: Some(match way { Way::ToResponder => (Channel { key: Key::Manual(k), n: a.n }, b), Way::ToInitiator => (a, Channel { key: Key::Manual(k), n: b.n }) }),
        installed: s.installed.push(k),
        careless: s.careless || s.installed.contains(k),
        given: if (way is ToResponder) == c.initiator { Seq::empty() } else { s.given },
        ..s
    }
}

// ---- Initialize() ----

pub open spec fn initial() -> State {
    State {
        phase: Phase::New, pos: 0, trail: Seq::empty(), hashed: Seq::empty(), mixed: Seq::empty(), n: 0, e: None, rs: None, re: None,
        psks: Seq::empty(), channels: None, sealed: Seq::empty(), installed: Seq::empty(), given: Seq::empty(), careless: false,
    }
}

/// The public key a pre-message names: the party's own, or the one it knows of the other.
pub open spec fn known_key(c: Setup, of_initiator: bool) -> Option<Bytes> {
    if of_initiator == c.initiator { match c.s { Some(p) => Some(p.public), None => None } } else { c.rs }
}

/// The keys the pre-messages name are there. No pattern here has an "e" in a pre-message.
pub open spec fn can_start(c: Setup) -> bool {
    &&& c.pattern.pre_initiator.len() > 0 ==> known_key(c, true) is Some
    &&& c.pattern.pre_responder.len() > 0 ==> known_key(c, false) is Some
}

pub open spec fn hash_known(c: Setup, s: State, pre: Seq<Token>, of_initiator: bool) -> State {
    if pre.len() > 0 { mix_hash(s, known_key(c, of_initiator).unwrap()) } else { s }
}

/// "Calls MixHash(prologue)", then "MixHash() once for each public key listed in the pre-messages", the initiator's first. In a PSK
/// handshake too: only "e" is mixed into the key.
pub open spec fn started(c: Setup) -> State {
    let s = mix_hash(State { phase: Phase::Handshake, rs: c.rs, psks: c.psks, ..initial() }, c.prologue);
    hash_known(c, hash_known(c, s, c.pattern.pre_initiator, true), c.pattern.pre_responder, false)
}

// ---- the actions ----

/// The call belongs to this phase.
pub open spec fn callable(s: State, call: Call) -> bool {
    match call {
        Call::Start => s.phase is New,
        Call::Write { .. } | Call::Read { .. } | Call::SetPsk { .. } | Call::IntoTransport | Call::IntoStateless => s.phase is Handshake,
        Call::Send { nonce, .. } | Call::Receive { nonce, .. } => if nonce is Some { s.phase is Stateless } else { s.phase is Transport },
        Call::SetReceivingNonce(_) => s.phase is Transport,
        Call::RekeySending | Call::RekeyReceiving | Call::Install { .. } => s.phase is Transport || s.phase is Stateless,
    }
}

/// `x` is a true reason to refuse the call.
pub open spec fn reason(c: Setup, s: State, e: Event, x: Refusal) -> bool {
    match e.call {
        Call::Write { payload, room } => no_write(c, s, payload, room, e.draw, x),
        Call::Read { message, room } => no_read(c, s, message, room, x),
        Call::SetPsk { at, psk } => x is Input && (psk.len() != psklen() || at >= s.psks.len()),
        Call::IntoTransport | Call::IntoStateless => x is HandshakeNotFinished && !finished(c, s),
        Call::Send { nonce, ad, payload, room } => no_send(c, s, nonce, payload, room, x),
        Call::Receive { nonce, ad, message, room } => no_receive(c, s, nonce, ad, message, room, x),
        _ => false,
    }
}

/// An ephemeral key is drawn only while a message with an "e" is written, and then a new one, unless one was fixed. The pair the DH
/// functions give is a pair.
pub open spec fn draw_ok(c: Setup, s: State, e: Event) -> bool {
    let needs = e.call is Write && my_turn(c, s) && !finished(c, s) && present(c, s).contains(Token::E) && c.fixed_e is None;
    &&& !(e.draw is Not) ==> needs
    &&& needs && !(e.answer is Refused) ==> e.draw is Pair
    &&& e.draw matches Draw::Pair(p) ==> p.public == (c.suite.dh.public)(p.private)
}

/// What the application is given when the call is not refused.
pub open spec fn result(c: Setup, s: State, e: Event) -> Answer {
    match e.call {
        Call::Write { payload, room } => Answer::Octets(written(c, s, payload, e.draw)),
        Call::Read { message, room } => Answer::Octets(payload_of(c, s, message).unwrap()),
        Call::Send { nonce, ad, payload, room } => Answer::Octets(ciphertext(c.suite, c.name, transport_seal(c, s, nonce, ad, payload))),
        Call::Receive { nonce, ad, message, room } => Answer::Octets(received_text(c, s, nonce, ad, message).unwrap()),
        _ => Answer::Done,
    }
}

/// A refused call is refused for a true reason, and a call is refused when there is one.
pub open spec fn can(c: Setup, s: State, e: Event) -> bool {
    &&& callable(s, e.call)
    &&& draw_ok(c, s, e)
    &&& e.call is Start ==> can_start(c)
    &&& match e.answer {
        Answer::Refused(x) => reason(c, s, e, x),
        a => a == result(c, s, e) && forall|x: Refusal| !reason(c, s, e, x),
    }
}

/// The state after a call that is not refused.
pub open spec fn done(c: Setup, s: State, e: Event) -> State {
    match e.call {
        Call::Start => started(c),
        Call::Write { payload, room } => after_write(c, s, payload, e.draw),
        Call::Read { message, room } => after_read(c, s, message),
        Call::SetPsk { at, psk } => State { psks: s.psks.update(at as int, Some(psk)), ..s },
        Call::IntoTransport => State { phase: Phase::Transport, ..s },
        Call::IntoStateless => State { phase: Phase::Stateless, ..s },
        Call::Send { nonce, ad, payload, room } => after_send(c, s, nonce, ad, payload),
        Call::Receive { nonce, .. } => after_receive(c, s, nonce),
        Call::RekeySending => after_rekey_sending(c, s),
        Call::RekeyReceiving => after_rekey_receiving(c, s),
        Call::Install { way, key } => installed(c, s, way, key),
        Call::SetReceivingNonce(n) => with_receiving(c, s, Channel { n, ..receiving(c, s) }),
    }
}

/// A refused call changes nothing. Only the two that end the handshake take the session with them (snow's `into_transport_mode`
/// takes the handshake by value).
pub open spec fn advance(c: Setup, s: State, e: Event) -> State {
    if !(e.answer is Refused) { done(c, s, e) }
    else if e.call is IntoTransport || e.call is IntoStateless { State { phase: Phase::Gone, ..s } }
    else { s }
}

pub enum Msg {
    /// A call, and the ephemeral key drawn during it.
    In(Call, Draw),
    /// ENCRYPT is used.
    Seal(Seal),
    Out(Answer),
}

/// What a call sends out: every use of ENCRYPT, and then the answer.
pub open spec fn outputs(c: Setup, s: State, e: Event) -> Seq<Msg> {
    let new = advance(c, s, e).sealed.skip(s.sealed.len() as int);
    Seq::new(new.len(), |i: int| Msg::Seal(new[i])).push(Msg::Out(e.answer))
}

pub struct P;

impl LogProtocol for P {
    type State = State;
    type Label = Event;
    type Field = ();
    type Value = State;
    type Msg = Msg;
    type Mark = ();
    type Consts = Setup;

    open spec fn mark_expose(_m: ()) -> bool { false }
    open spec fn init() -> State { initial() }
    open spec fn init_ok(s: State, _c: Setup) -> bool { s == initial() }
    open spec fn apply(_s: State, _f: (), v: State) -> State { v }
    open spec fn enabled(_s: State, e: Entry<P>) -> bool {
        match e {
            Entry::Recv(i, m) => i == 0 && m is In,
            Entry::Send(i, m) => i == 1 && !(m is In),
            Entry::Set(_, _) | Entry::Close(_) => true,
            _ => false,
        }
    }
    open spec fn action_holds(e: Event, s: State, t: State, c: Setup, sent: Seq<Msg>) -> bool {
        can(c, s, e) && t == advance(c, s, e) && sent == outputs(c, s, e)
    }
    open spec fn next(s: State, t: State, c: Setup) -> bool {
        exists|e: Event| can(c, s, e) && t == #[trigger] advance(c, s, e)
    }
    proof fn lemma_init_ok(_c: Setup) {}
    proof fn lemma_action_next(e: Event, s: State, t: State, _c: Setup, sent: Seq<Msg>) {}
}

impl LocalInv for P {
    open spec fn label_compatible(e: Event, trigger: Option<Entry<P>>) -> bool { trigger == Some(Entry::<P>::Recv(0, Msg::In(e.call, e.draw))) }
    open spec fn dst_ok(_e: Event, _trigger: Option<Entry<P>>, dst: int) -> bool { dst == 1 }
}

} // verus!
