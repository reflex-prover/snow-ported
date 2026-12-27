//! The contracts of the crate's public functions and of the host's traits, said a second time. The claim runs the functions in one
//! driver (`drive.rs`); this file holds for any caller, and fails if a contract is weakened or a precondition is strengthened there,
//! or if the host is asked for more, or promised less. At the end, a host that does what it is asked: the premise can be met.
use vstd::prelude::*;
use vstd::utf8::encode_utf8;
use super::builder::{octets_of, pair_of, setup_for, unfit, Builder, Wishes};
use super::cipherstate::CipherState;
use super::constants::{CIPHERKEYLEN, MAXBLOCKLEN, MAXDHLEN, MAXHASHLEN, PSKLEN, TAGLEN};
use super::drive::{self, Choice, Op, Outcome};
use super::error::{refusal, Error, InitStage, PatternProblem, Prerequisite, StateProblem};
use super::handshakestate::HandshakeState;
use super::hosts::{inputs_fixed, outer_input};
use super::journal::{deeds, Journal};
use super::params::patterns::{has_static, messages, modified, name_of, problem, tokens, with_psk_flag, HandshakeTokens};
use super::params::{BaseChoice, CipherChoice, DHChoice, HandshakeChoice, HashChoice, NoiseParams};
use super::resolvers::{BoxedCryptoResolver, CryptoResolver, FallbackResolver};
use super::stateless_transportstate::StatelessTransportState;
use super::transport_proof::{call, install, rekey_call};
use super::transportstate::TransportState;
use super::types::{cipher_ok, dh_ok, hash_ok, Cipher, Dh, Hash, Random};
use crate::protocol::Noise::crypto::{self, keylen, maxnonce, taglen, zeros, Bytes, CipherFns, DhFns, HashFns, Pair};
use crate::protocol::Noise::pattern::{base, Token};
use crate::protocol::Noise::schedule::{chain, digest, key_octets, material, Key, Way};
use crate::protocol::Noise::session::{self, *};

verus! {

// ---- what the contracts say, in full ----

/// One call was made on the session, with this answer: the model allows it, the state is the one that the model gives, and what crossed
/// is the call, with the key pair drawn in it, and the encryptions and the answer that the model gives. The host's ledger still says
/// what the log says: the host drew that key pair and made those encryptions, and was asked for nothing else.
pub open spec fn one_call(j: Journal, j0: Journal, call: Call, answer: Answer) -> bool {
    let c = j0.setup();
    let s = j0.state();
    let e = Event { call, draw: j.last().draw, answer };
    &&& j.inv() && j.setup() == c && can(c, s, e) && j.state() == advance(c, s, e)
    &&& j.received@ == j0.received@.push(Msg::In(call, e.draw))
    &&& j.sent@ == j0.sent@ + outputs(c, s, e)
    &&& j.ledger.id() == c.ledger && j.ledger@ == deeds(c, j.log@)
}

/// The result of a function that writes `n` octets to a buffer, as the model's answer.
pub open spec fn as_answer(r: Result<usize, Error>, buffer: Bytes) -> Answer {
    match r { Ok(n) => Answer::Octets(buffer.take(n as int)), Err(e) => Answer::Refused(refusal(e).unwrap()) }
}

pub open spec fn as_done<T>(r: Result<T, Error>) -> Answer { match r { Ok(_) => Answer::Done, Err(e) => Answer::Refused(refusal(e).unwrap()) } }

/// The result has a meaning: a length within the buffer, whose size is what it was, or an error of the model.
pub open spec fn within(r: Result<usize, Error>, buffer: Bytes, before: Bytes) -> bool {
    buffer.len() == before.len() && match r { Ok(n) => n <= buffer.len(), Err(e) => refusal(e) is Some }
}

/// From octet `n` on, the buffer is as it was.
pub open spec fn only_first(buffer: Bytes, before: Bytes, n: int) -> bool { forall|i: int| n <= i < buffer.len() ==> #[trigger] buffer[i] == before[i] }

/// What a message that is written leaves in the buffer: itself; if it is refused, nothing.
pub open spec fn left_by_send(r: Result<usize, Error>, buffer: Bytes, before: Bytes) -> bool { match r { Ok(n) => only_first(buffer, before, n as int), Err(_) => buffer == before } }

/// What a message that is read leaves in the buffer: what the host's `decrypt` leaves there, which is the payload, and behind it no more
/// than the 16 octets of a tag. If it is refused, nothing, but for one case: the payload was reached (`reached`) and does not
/// authenticate. Then it may be what `decrypt` leaves, no more than the message is long.
pub open spec fn left_by_receive(r: Result<usize, Error>, message: Bytes, buffer: Bytes, before: Bytes, left: Bytes, reached: bool) -> bool {
    match r {
        Ok(n) => buffer == left && only_first(buffer, before, n + 16),
        Err(e) => buffer == before || e is Decrypt && reached && buffer == left && only_first(buffer, before, message.len() as int),
    }
}

/// The payload of a handshake message is reached: it is the other party's turn, the handshake is not over, the message is not too long,
/// all its tokens can be read, so a static key in it was authenticated; the payload is encrypted, has a tag and finds room.
pub open spec fn payload_reached(c: Setup, s: State, message: Bytes, room: nat) -> bool {
    let start = Walk { s, text: message };
    let w = read_tokens(c, start, present(c, s));
    &&& !session::my_turn(c, s) && s.pos < c.pattern.messages.len() && message.len() <= 65535 && read_fault(c, start, present(c, s)) is None
    &&& w.s.mixed.len() > 0 && 16 <= w.text.len() <= room + 16
}

/// A transport message is reached: the party may receive, the message has a tag and is not too long, its payload finds room, and the
/// nonce is not the reserved one.
pub open spec fn message_reached(c: Setup, s: State, nonce: Option<nat>, message: Bytes, room: nat) -> bool {
    !(c.pattern.oneway && c.initiator) && 16 <= message.len() <= 65535 && message.len() <= room + 16
        && (match nonce { Some(n) => n, None => receiving(c, s).n }) < 0xffff_ffff_ffff_ffff
}

/// What the host's `decrypt` leaves of a transport message, under the key of the direction and its count, or the application's nonce.
pub open spec fn received(c: Setup, s: State, nonce: Option<nat>, ad: Bytes, message: Bytes, before: Bytes) -> Bytes {
    let x = receiving(c, s);
    (c.suite.cipher.left)(key_octets(c.suite, c.name, x.key), match nonce { Some(n) => n, None => x.n }, ad, message, before)
}

/// What is left of the payload of a handshake message, once its tokens are read: if there is a key by then, what the host's `decrypt`
/// leaves; if there is none, the payload itself, and nothing behind it is touched.
pub open spec fn payload_left(c: Setup, s: State, message: Bytes, before: Bytes) -> Bytes {
    let w = read_tokens(c, Walk { s, text: message }, present(c, s));
    if w.s.mixed.len() > 0 { (c.suite.cipher.left)(key_octets(c.suite, c.name, Key::Handshake(w.s.mixed)), w.s.n, handshake_hash(c, w.s), w.text, before) }
    else { w.text + before.skip(w.text.len() as int) }
}

/// The first `k` tokens of the next message, as they are sent when `d` is drawn.
pub open spec fn first_tokens(c: Setup, s: State, d: Draw, k: int) -> Bytes { write_tokens(c, Walk { s, text: seq![] }, present(c, s).take(k), ephemeral(c, d)).text }

/// These tokens can be written: it is this party's turn, and nothing is missing for any of them.
pub open spec fn can_be_sent(c: Setup, s: State, d: Draw, k: int) -> bool {
    session::my_turn(c, s) && s.pos < c.pattern.messages.len() && write_fault(c, Walk { s, text: seq![] }, present(c, s).take(k), ephemeral(c, d)) is None
}

proof fn one(j: Journal, j0: Journal)
    requires j.did(j0, j.last()),
    ensures one_call(j, j0, j.last().call, j.last().answer),
{
    assert(j.received@ =~= j0.received@.push(Msg::In(j.last().call, j.last().draw)));
    reveal(Journal::ready);
    assert(j.ledger@ =~= deeds(j0.setup(), j.log@));
}

/// The same, of a call that draws no key pair.
proof fn one_plain(j: Journal, j0: Journal, e: Event)
    requires j.did(j0, e),
    ensures one_call(j, j0, e.call, e.answer), j.last() == e,
{
    one(j, j0);
}

// ---- the builder ----

pub fn builder<'b>(params: NoiseParams, resolver: BoxedCryptoResolver) -> (r: Builder<'b>)
    ensures
        r.params == params, r.resolver == resolver,
        r.wishes().s is None, r.wishes().fixed_e is None, r.wishes().rs is None, r.wishes().prologue is None, r.wishes().psks.len() == 10,
        forall|i: int| 0 <= i < 10 ==> #[trigger] r.wishes().psks[i] is None,
{
    Builder::with_resolver(params, resolver)
}

pub fn builder_psk<'b>(b: Builder<'b>, location: u8, key: &'b [u8; PSKLEN]) -> (r: Result<Builder<'b>, Error>)
    ensures
        match r {
            Ok(x) => {
                &&& location < 10 && b.wishes().psks[location as int] is None && x.params == b.params && x.resolver == b.resolver
                &&& x.wishes() == (Wishes { psks: b.wishes().psks.update(location as int, Some(key@)), ..b.wishes() })
            },
            Err(e) => if location >= 10 { e == Error::Init(InitStage::ValidatePskPosition) } else { b.wishes().psks[location as int] is Some && e == Error::Init(InitStage::ParameterOverwrite) },
        },
{
    let r = b.psk(location, key);
    proof { if r is Ok { assert(r->Ok_0.wishes().psks =~= b.wishes().psks.update(location as int, Some(key@))); } }
    r
}

pub fn builder_local_private_key<'b>(b: Builder<'b>, key: &'b [u8]) -> (r: Result<Builder<'b>, Error>)
    ensures
        match r {
            Ok(x) => b.wishes().s is None && x.params == b.params && x.resolver == b.resolver && x.wishes() == (Wishes { s: Some(key@), ..b.wishes() }),
            Err(e) => b.wishes().s is Some && e == Error::Init(InitStage::ParameterOverwrite),
        },
{
    b.local_private_key(key)
}

pub fn builder_fixed_ephemeral_key<'b>(b: Builder<'b>, key: &'b [u8]) -> (r: Builder<'b>)
    ensures r.params == b.params, r.resolver == b.resolver, r.wishes() == (Wishes { fixed_e: Some(key@), ..b.wishes() }),
{
    b.fixed_ephemeral_key_for_testing_only(key)
}

pub fn builder_prologue<'b>(b: Builder<'b>, key: &'b [u8]) -> (r: Result<Builder<'b>, Error>)
    ensures
        match r {
            Ok(x) => b.wishes().prologue is None && x.params == b.params && x.resolver == b.resolver && x.wishes() == (Wishes { prologue: Some(key@), ..b.wishes() }),
            Err(e) => b.wishes().prologue is Some && e == Error::Init(InitStage::ParameterOverwrite),
        },
{
    b.prologue(key)
}

pub fn builder_remote_public_key<'b>(b: Builder<'b>, key: &'b [u8]) -> (r: Result<Builder<'b>, Error>)
    ensures
        match r {
            Ok(x) => b.wishes().rs is None && x.params == b.params && x.resolver == b.resolver && x.wishes() == (Wishes { rs: Some(key@), ..b.wishes() }),
            Err(e) => b.wishes().rs is Some && e == Error::Init(InitStage::ParameterOverwrite),
        },
{
    b.remote_public_key(key)
}

// What the hash function was given last. A host's hash object may still have it after it gave the hash (`HashHost`); it has nothing else.

/// In a MixHash(): the hash of the transcript, and what was mixed in.
pub open spec fn hashed_input(c: Setup, s: State) -> Bytes { digest(c.suite.hash, c.name, s.hashed.drop_last()) + s.hashed.last() }

/// In a MixKey(): the second half of the HMAC for the second output of its HKDF.
pub open spec fn mixed_input(c: Setup, s: State) -> Bytes { second_output(c.suite.hash, chain(c.suite.hash, c.name, s.mixed.drop_last()), material(s.mixed.last())) }

/// In Split(): the same, of no input.
pub open spec fn split_input(c: Setup, s: State) -> Bytes { second_output(c.suite.hash, chain(c.suite.hash, c.name, s.mixed), seq![]) }

pub open spec fn second_output(h: HashFns, ck: Bytes, ikm: Bytes) -> Bytes { outer_input(h, crypto::hmac(h, ck, ikm), crypto::hkdf(h, ck, ikm).0 + seq![2u8]) }

pub open spec fn kept_input(data: Bytes, input: Bytes) -> bool { data == input || data.len() == 0 }

/// In a new session, the objects of the host that have no key of the session are as the resolver gave them: the generator, the three
/// ciphers, and the key pairs that nobody described.
pub open spec fn new_objects<'b>(h: HandshakeState, b: Builder<'b>) -> bool {
    let r = b.resolver;
    let unused = |x: CipherState| r.fresh_cipher(b.params.cipher, x.cipher) && x.n == 0 && !x.has_key;
    &&& r.fresh_rng(h.rng) && unused(h.symmetricstate.cipherstate) && unused(h.cipherstates.0) && unused(h.cipherstates.1)
    &&& b.wishes().s is None ==> r.fresh_dh(b.params.dh, h.s.inner)
    &&& b.wishes().fixed_e is None ==> r.fresh_dh(b.params.dh, h.e.inner)
    &&& !h.e.on
}

/// Built exactly when nothing speaks against it; the session is the one that was described, and it has started.
pub fn build<'b>(b: Builder<'b>, initiator: bool, Tracked(j): Tracked<&mut Journal>) -> (r: Result<HandshakeState, Error>)
    requires b.resolver.sound(), old(j).inv(), old(j).state() == initial(), old(j).setup() == setup_for(b.resolver, b.params, b.wishes(), initiator),
    ensures
        match r {
            Ok(h) => {
                &&& h.stands(j.setup(), j.state()) && one_call(*j, *old(j), Call::Start, Answer::Done) && b.params.handshake.chosen() is Some
                &&& h.params == b.params && new_objects(h, b)
                &&& kept_input(h.symmetricstate.hasher.data(), hashed_input(j.setup(), j.state()))
                &&& forall|e: Error| !#[trigger] unfit(b.resolver, b.params, b.wishes(), initiator, e)
            },
            Err(e) => *j == *old(j) && unfit(b.resolver, b.params, b.wishes(), initiator, e),
        },
{
    let ghost j0 = *old(j);
    let r = if initiator { b.build_initiator(Tracked(&mut *j)) } else { b.build_responder(Tracked(&mut *j)) };
    proof { if r is Ok { one_plain(*j, j0, Event { call: Call::Start, draw: Draw::Not, answer: Answer::Done }); inputs_meant(j.setup(), j.state()); } }
    r
}

/// An error keeps its reason.
pub fn errors_from(pattern: PatternProblem, init: InitStage, prereq: Prerequisite, state: StateProblem) -> (r: (Error, Error, Error, Error))
    ensures r == (Error::Pattern(pattern), Error::Init(init), Error::Prereq(prereq), Error::State(state)),
{
    (Error::from(pattern), Error::from(init), Error::from(prereq), Error::from(state))
}

/// The parameters are the ones given.
pub fn params_new(name: String, base: BaseChoice, handshake: HandshakeChoice, dh: DHChoice, cipher: CipherChoice, hash: HashChoice) -> (r: NoiseParams)
    ensures r.name == name, r.base == base, r.handshake == handshake, r.dh == dh, r.cipher == cipher, r.hash == hash,
{
    NoiseParams::new(name, base, handshake, dh, cipher, hash)
}

/// The resolver that is asked first is the first.
pub fn fallback_new(preferred: BoxedCryptoResolver, fallback: BoxedCryptoResolver) -> (r: FallbackResolver)
    ensures r.preferred == preferred, r.fallback == fallback,
{
    FallbackResolver::new(preferred, fallback)
}

/// What a pattern says of itself: whether all its messages go one way, which static keys it needs before the handshake, and whether it
/// has a psk modifier.
pub fn pattern_look(h: &HandshakeChoice, initiator: bool) -> (r: (bool, bool, bool, bool))
    ensures
        r.0 == base(name_of(h.pattern)).oneway, r.1 == has_static(base(name_of(h.pattern)), initiator),
        r.2 == ((if initiator { base(name_of(h.pattern)).pre_responder } else { base(name_of(h.pattern)).pre_initiator }).len() > 0),
        r.3 == exists|i: int| 0 <= i < h.modifiers.list@.len() && #[trigger] h.modifiers.list@[i] is Psk,
{
    (h.pattern.is_oneway(), h.pattern.needs_local_static_key(initiator), h.pattern.need_known_remote_pubkey(initiator), h.is_psk())
}

/// The messages of a pattern, or why there is no such pattern.
pub fn pattern_tokens(h: &HandshakeChoice) -> (r: Result<HandshakeTokens, Error>)
    ensures
        match (r, modified(name_of(h.pattern), h.modifiers.list@)) {
            (Ok(t), Some(p)) => tokens(t.premsg_pattern_i@) == p.pre_initiator && tokens(t.premsg_pattern_r@) == p.pre_responder && messages(t.msg_patterns@) == p.messages,
            (Err(e), None) => problem(name_of(h.pattern), h.modifiers.list@) matches Some(q) && e == Error::Pattern(q),
            _ => false,
        },
{
    HandshakeTokens::try_from(h)
}

// ---- the handshake ----

/// A cipher state that is not in use, or has this key of the session and this count.
pub open spec fn has_channel(x: CipherState, c: Setup, k: Option<Channel>) -> bool {
    &&& x.cipher.fns() == c.suite.cipher && x.cipher.ledger() == c.ledger && x.has_key == (k is Some)
    &&& k matches Some(q) ==> x.cipher.key() == key_octets(c.suite, c.name, q.key) && x.n == q.n
}

/// The object of a handshake, field for field: it has the two transport keys exactly when all the messages are done, and it draws from
/// the generator that the session was given. Its arrays have the hash, the chaining key, the key of the handshake and the keys of the
/// other party, and zeros behind them or instead. Its patterns, its preshared keys, its role and the party's own keys are the session's.
pub proof fn handshake_holds(h: HandshakeState, c: Setup, s: State)
    requires h.stands(c, s),
    ensures
        h.cipherstates.0.has_key == (s.pos >= c.pattern.messages.len()), h.cipherstates.1.has_key == (s.pos >= c.pattern.messages.len()),
        h.rng.source() == c.rng, h.rng.ledger() == c.ledger,
        h.symmetricstate.inner.h@ == handshake_hash(c, s) + zeros((64 - c.suite.hash.hashlen) as nat),
        h.symmetricstate.inner.ck@ == chain(c.suite.hash, c.name, s.mixed) + zeros((64 - c.suite.hash.hashlen) as nat),
        h.symmetricstate.inner.cipher_key@ == if s.mixed.len() > 0 { key_octets(c.suite, c.name, Key::Handshake(s.mixed)) } else { zeros(32) },
        h.rs.inner@ == in_array(s.rs, c.suite.dh.publen), h.re.inner@ == in_array(s.re, c.suite.dh.publen),
        h.rs.on == (s.rs is Some), h.re.on == (s.re is Some),
        h.symmetricstate.hasher.fns() == c.suite.hash, h.symmetricstate.inner.has_key == (s.mixed.len() > 0),
        // without a key the cipher state of the handshake is not read
        s.mixed.len() > 0 ==> h.symmetricstate.cipherstate.has_key && h.symmetricstate.cipherstate.n == s.n && h.symmetricstate.cipherstate.cipher.key() == key_octets(c.suite, c.name, Key::Handshake(s.mixed)),
        has_channel(h.cipherstates.0, c, match s.channels { Some((a, _)) => Some(a), None => None }),
        has_channel(h.cipherstates.1, c, match s.channels { Some((_, b)) => Some(b), None => None }),
        h.s.on == (c.s is Some), c.s matches Some(p) ==> h.s.inner.pair() == p, h.s.inner.fns() == c.suite.dh, h.e.inner.fns() == c.suite.dh,
        s.e matches Some(p) ==> h.e.on && h.e.inner.pair() == p,
        h.fixed_ephemeral == (c.fixed_e is Some), c.fixed_e matches Some(p) ==> h.e.inner.pair() == p,
        h.initiator == c.initiator, h.my_turn == session::my_turn(c, s), h.pattern_position == s.pos, messages(h.message_patterns@) == c.pattern.messages,
        h.psks@.len() == s.psks.len(), forall|i: int| 0 <= i < s.psks.len() ==> #[trigger] s.psks[i] == (match h.psks@[i] { Some(k) => Some(k@), None => None }),
        h.params.handshake.chosen() == Some(c.pattern), base(name_of(h.params.handshake.pattern)).oneway == c.pattern.oneway,
{
    reveal(HandshakeState::mid);
    reveal(super::symmetricstate::SymmetricState::stands);
    reveal(super::types::suite_ok);
    with_psk_flag(name_of(h.params.handshake.pattern), h.params.handshake.modifiers.list@);
    assert(h.symmetricstate.inner.h@ =~= handshake_hash(c, s) + zeros((64 - c.suite.hash.hashlen) as nat));
    assert(h.symmetricstate.inner.ck@ =~= chain(c.suite.hash, c.name, s.mixed) + zeros((64 - c.suite.hash.hashlen) as nat));
    assert(s.mixed.len() == 0 ==> h.symmetricstate.inner.cipher_key@ =~= zeros(32));
    assert(h.rs.inner@ =~= in_array(s.rs, c.suite.dh.publen));
    assert(h.re.inner@ =~= in_array(s.re, c.suite.dh.publen));
}

/// The object of the transport phase, field for field: the keys and the counts of the two directions, the role, whether the pattern is
/// one-way, and the other party's key.
pub proof fn transport_holds(t: TransportState, c: Setup, s: State)
    requires t.stands(c, s),
    ensures
        s.channels is Some, has_channel(t.cipherstates.0, c, Some(s.channels.unwrap().0)), has_channel(t.cipherstates.1, c, Some(s.channels.unwrap().1)),
        t.initiator == c.initiator, base(name_of(t.pattern)).oneway == c.pattern.oneway,
        t.pub_len == c.suite.dh.publen, t.rs.on == (s.rs is Some), t.rs.inner@ == in_array(s.rs, c.suite.dh.publen),
{
    reveal(super::types::suite_ok);
    assert(t.rs.inner@ =~= in_array(s.rs, c.suite.dh.publen));
}

/// The same without counts: there the application gives the nonce.
pub proof fn stateless_holds(t: StatelessTransportState, c: Setup, s: State)
    requires t.stands(c, s),
    ensures
        s.channels is Some, t.cipherstates.0.has_key, t.cipherstates.1.has_key,
        t.cipherstates.0.cipher.key() == key_octets(c.suite, c.name, s.channels.unwrap().0.key), t.cipherstates.0.cipher.fns() == c.suite.cipher,
        t.cipherstates.1.cipher.key() == key_octets(c.suite, c.name, s.channels.unwrap().1.key), t.cipherstates.1.cipher.fns() == c.suite.cipher,
        t.cipherstates.0.cipher.ledger() == c.ledger, t.cipherstates.1.cipher.ledger() == c.ledger,
        t.initiator == c.initiator, base(name_of(t.pattern)).oneway == c.pattern.oneway,
        t.pub_len == c.suite.dh.publen, t.rs.on == (s.rs is Some), t.rs.inner@ == in_array(s.rs, c.suite.dh.publen),
{
    reveal(super::types::suite_ok);
    assert(t.rs.inner@ =~= in_array(s.rs, c.suite.dh.publen));
}

/// A key of the other party in an array of 56 octets.
pub open spec fn in_array(k: Option<Bytes>, publen: nat) -> Bytes { match k { Some(b) => b + zeros((56 - publen) as nat), None => zeros(56) } }

/// What a message that is written can change in the object: the generator and the ephemeral key, if one is drawn, the transcript and its
/// key, the two transport keys, and whose turn it is. Nothing else.
pub open spec fn wrote_only(h: HandshakeState, h0: HandshakeState, d: Draw) -> bool {
    &&& h == (HandshakeState {
        rng: h.rng, e: h.e, symmetricstate: h.symmetricstate, cipherstates: h.cipherstates, my_turn: h.my_turn, pattern_position: h.pattern_position, ..h0
    })
    &&& d is Not ==> h.rng == h0.rng && h.e.inner == h0.e.inner
}

/// And one that is read: the other party's keys, instead of the generator and the ephemeral key.
pub open spec fn read_only(h: HandshakeState, h0: HandshakeState) -> bool {
    h == (HandshakeState {
        rs: h.rs, re: h.re, symmetricstate: h.symmetricstate, cipherstates: h.cipherstates, my_turn: h.my_turn, pattern_position: h.pattern_position, ..h0
    })
}

/// Clause 3 for the object: after an error it is the object that it was, but for what no later call reads. The key pair of `e` is read
/// only when it is part of the session (`e` of the model) or fixed; the message that sends another overwrites it. The cipher of the
/// handshake is read only when it has a key.
pub open spec fn left_alone(h: HandshakeState, h0: HandshakeState, s: State) -> bool {
    &&& h == (HandshakeState { rng: h.rng, symmetricstate: h.symmetricstate, e: h.e, ..h0 })
    &&& h.symmetricstate.inner == h0.symmetricstate.inner && h.symmetricstate.hasher.fns() == h0.symmetricstate.hasher.fns()
    &&& h.symmetricstate.cipherstate.cipher.fns() == h0.symmetricstate.cipherstate.cipher.fns()
    &&& h.symmetricstate.cipherstate.cipher.ledger() == h0.symmetricstate.cipherstate.cipher.ledger()
    &&& h.rng.source() == h0.rng.source() && h.rng.ledger() == h0.rng.ledger()
    &&& h0.symmetricstate.inner.has_key ==> {
        &&& h.symmetricstate.cipherstate.n == h0.symmetricstate.cipherstate.n && h.symmetricstate.cipherstate.has_key == h0.symmetricstate.cipherstate.has_key
        &&& h.symmetricstate.cipherstate.cipher.key() == h0.symmetricstate.cipherstate.cipher.key()
    }
    &&& s.e is Some ==> h.e == h0.e
    &&& h0.fixed_ephemeral ==> h.e.inner == h0.e.inner
}

/// What a message that is done leaves in the objects of the host that no later call reads. `s0` is the state before it, `s` after it. The
/// hash object has the last input of the message, or of Split() after the last message, or nothing. The cipher of the handshake is the
/// one that it was until there is a key; the ephemeral key pair, unless one was drawn.
pub open spec fn objects_after(h: HandshakeState, h0: HandshakeState, c: Setup, s0: State, s: State) -> bool {
    &&& kept_input(h.symmetricstate.hasher.data(), if s.pos == c.pattern.messages.len() { split_input(c, s) } else { hashed_input(c, s) })
    &&& s.mixed.len() == 0 ==> h.symmetricstate.cipherstate == h0.symmetricstate.cipherstate
    &&& s.e == s0.e ==> h.e == h0.e
}

/// And one that is refused when it had come to `s`, by the token `t` if by any. The hash object has the last input of that token, or
/// nothing. If the session had no key, the cipher has the one that the message made, if it made one. The ephemeral key pair is the one of
/// the message, if it had come to one; a generator that `failed` has left the pair alone.
pub open spec fn objects_left(h: HandshakeState, h0: HandshakeState, c: Setup, s0: State, s: State, t: Option<Token>, failed: bool) -> bool {
    let x = h.symmetricstate;
    let x0 = h0.symmetricstate;
    &&& match t {
        None => x.hasher == x0.hasher,
        Some(Token::S) | Some(Token::Psk(_)) => kept_input(x.hasher.data(), hashed_input(c, s)),
        Some(Token::E) => kept_input(x.hasher.data(), if c.pattern.psk { mixed_input(c, s) } else { hashed_input(c, s) }),
        Some(_) => kept_input(x.hasher.data(), mixed_input(c, s)),
    }
    &&& s0.mixed.len() == 0 && s.mixed.len() == 0 ==> x.cipherstate == x0.cipherstate
    &&& s0.mixed.len() == 0 && s.mixed.len() > 0 ==> has_channel(x.cipherstate, c, Some(Channel { key: Key::Handshake(s.mixed), n: s.n }))
    &&& s.e matches Some(p) ==> h.e.on && h.e.inner.pair() == p
    &&& s.e is None && !failed ==> h.e == h0.e
    &&& s.e is None && failed ==> h.e.on == h0.e.on && h.e.inner.pair() == h0.e.inner.pair()
}

/// The token before the one at `k`.
pub open spec fn token_before(c: Setup, s: State, k: int) -> Option<Token> { if k > 0 { Some(present(c, s)[k - 1]) } else { None } }

/// The first `k` tokens of the next message can be read: it is the other party's turn, and nothing speaks against any of them.
pub open spec fn can_be_taken(c: Setup, s: State, message: Bytes, k: int) -> bool {
    !session::my_turn(c, s) && s.pos < c.pattern.messages.len() && message.len() <= 65535 && read_fault(c, Walk { s, text: message }, present(c, s).take(k)) is None
}

/// The state after them, and after the first `k` of a message that is written.
pub open spec fn taken(c: Setup, s: State, message: Bytes, k: int) -> State { read_tokens(c, Walk { s, text: message }, present(c, s).take(k)).s }

pub open spec fn sent(c: Setup, s: State, d: Draw, k: int) -> State { write_tokens(c, Walk { s, text: seq![] }, present(c, s).take(k), ephemeral(c, d)).s }

/// These are the inputs that the contracts name.
proof fn inputs_meant(c: Setup, s: State)
    ensures
        super::symmetricstate::last_hashed(c, s) == hashed_input(c, s), super::symmetricstate::last_mixed(c, s) == mixed_input(c, s),
        super::symmetricstate::last_split(c, s) == split_input(c, s),
{
    reveal(super::symmetricstate::hash_end); reveal(super::symmetricstate::mix_end); reveal(super::symmetricstate::split_end);
    inputs_fixed(c.suite.hash, chain(c.suite.hash, c.name, s.mixed.drop_last()), material(s.mixed.last()), seq![]);
    inputs_fixed(c.suite.hash, chain(c.suite.hash, c.name, s.mixed), seq![], seq![]);
}

/// So what is said of a message there is what is said here.
proof fn objects_meant(h: HandshakeState, h0: HandshakeState, c: Setup, s0: State, s: State, t: Option<Token>, d: Draw)
    requires h0.stands(c, s0), h.stands(c, s0) || h.stands(c, s),
    ensures
        h.settled(h0, c, s0, s) && (s.channels is Some <==> s.pos == c.pattern.messages.len()) ==> objects_after(h, h0, c, s0, s),
        h.stopped(h0, c, s0, s, t, d) ==> objects_left(h, h0, c, s0, s, t, d is Failed),
{
    inputs_meant(c, s);
    reveal(HandshakeState::settled);
    reveal(HandshakeState::mid);
    reveal(super::symmetricstate::SymmetricState::stands);
}

proof fn stopped_writing_meant(h: HandshakeState, h0: HandshakeState, c: Setup, s: State, d: Draw)
    requires h0.stands(c, s), h.stands(c, s), h.stopped_writing(h0, c, s, d),
    ensures
        exists|k: int| 0 <= k <= present(c, s).len() && (k == 0 || can_be_sent(c, s, d, k)) && objects_left(h, h0, c, s, #[trigger] sent(c, s, d, k), token_before(c, s, k), d is Failed),
{
    reveal(HandshakeState::stopped_writing);
    let w = Walk { s, text: seq![] };
    let k = choose|k: int| 0 <= k <= present(c, s).len() && (k == 0 || can_be_sent(c, s, d, k))
        && h.stopped(h0, c, s, (#[trigger] write_tokens(c, w, present(c, s).take(k), ephemeral(c, d))).s, token_before(c, s, k), d);
    objects_meant(h, h0, c, s, sent(c, s, d, k), token_before(c, s, k), d);
}

proof fn stopped_reading_meant(h: HandshakeState, h0: HandshakeState, c: Setup, s: State, message: Bytes)
    requires h0.stands(c, s), h.stands(c, s), h.stopped_reading(h0, c, s, message),
    ensures
        exists|k: int| 0 <= k <= present(c, s).len() && (k == 0 || can_be_taken(c, s, message, k)) && objects_left(h, h0, c, s, #[trigger] taken(c, s, message, k), token_before(c, s, k), false),
{
    reveal(HandshakeState::stopped_reading);
    let w = Walk { s, text: message };
    let k = choose|k: int| 0 <= k <= present(c, s).len() && (k == 0 || can_be_taken(c, s, message, k))
        && h.stopped(h0, c, s, (#[trigger] read_tokens(c, w, present(c, s).take(k))).s, token_before(c, s, k), Draw::Not);
    objects_meant(h, h0, c, s, taken(c, s, message, k), token_before(c, s, k), Draw::Not);
}

#[verifier::spinoff_prover]
pub fn write_message(h: &mut HandshakeState, payload: &[u8], message: &mut [u8], Tracked(j): Tracked<&mut Journal>) -> (r: Result<usize, Error>)
    requires old(j).inv(), old(h).stands(old(j).setup(), old(j).state()), payload@.len() <= isize::MAX,
    ensures
        h.stands(j.setup(), j.state()), within(r, message@, old(message)@),
        // the message and no more; if it is refused, no more than its first tokens, up to where it cannot go on; out of turn, nothing
        r matches Ok(n) ==> only_first(message@, old(message)@, n as int),
        r is Err ==> message@ == old(message)@ || exists|k: int| 0 <= k <= present(old(j).setup(), old(j).state()).len() && can_be_sent(old(j).setup(), old(j).state(), j.last().draw, k)
            && message@ == #[trigger] first_tokens(old(j).setup(), old(j).state(), j.last().draw, k) + old(message)@.skip(first_tokens(old(j).setup(), old(j).state(), j.last().draw, k).len() as int),
        r is Err && (!session::my_turn(old(j).setup(), old(j).state()) || finished(old(j).setup(), old(j).state())) ==> message@ == old(message)@,
        one_call(*j, *old(j), Call::Write { payload: payload@, room: old(message)@.len() }, as_answer(r, message@)),
        r is Err ==> j.state() == old(j).state() && left_alone(*h, *old(h), old(j).state()),
        // the objects for the transport keys are not touched before the last message
        old(j).state().pos + 1 < old(j).setup().pattern.messages.len() ==> h.cipherstates == old(h).cipherstates, wrote_only(*h, *old(h), j.last().draw),
        // the other objects of the host, for any number of tokens that it may have come to
        r is Ok ==> objects_after(*h, *old(h), old(j).setup(), old(j).state(), j.state()),
        r is Err ==> exists|k: int| 0 <= k <= present(old(j).setup(), old(j).state()).len() && (k == 0 || can_be_sent(old(j).setup(), old(j).state(), j.last().draw, k))
            && objects_left(*h, *old(h), old(j).setup(), old(j).state(), #[trigger] sent(old(j).setup(), old(j).state(), j.last().draw, k), token_before(old(j).setup(), old(j).state(), k), j.last().draw is Failed),
{
    hide(objects_after);
    hide(objects_left);
    let ghost j0 = *old(j);
    let r = h.write_message(payload, message, Tracked(&mut *j));
    proof { one(*j, j0); reveal(HandshakeState::mid); reveal(super::symmetricstate::SymmetricState::stands); }
    proof {
        if r is Err {
            let m = super::write_proof::Writing { j0, payload: payload@, room: message@.len(), before: old(message)@ };
            let d = j.last().draw;
            reveal(super::write_proof::Writing::at); reveal(super::write_proof::Writing::writable);
            let k = choose|k: int| 0 <= k <= m.ts().len() && m.writable(k, d) && message@ == #[trigger] m.at(k, d).text + m.before.skip(m.at(k, d).text.len() as int);
            assert(m.at(k, d).text == first_tokens(j0.setup(), j0.state(), d, k));
            if k == 0 { assert(m.ts().take(0) =~= seq![]); assert(message@ =~= old(message)@); }
        }
    }
    proof {
        if r is Ok { objects_meant(*h, *old(h), j0.setup(), j0.state(), j.state(), None, j.last().draw); }
        else { stopped_writing_meant(*h, *old(h), j0.setup(), j0.state(), j.last().draw); }
    }
    r
}

#[verifier::spinoff_prover]
pub fn read_message(h: &mut HandshakeState, message: &[u8], payload: &mut [u8], Tracked(j): Tracked<&mut Journal>) -> (r: Result<usize, Error>)
    requires old(j).inv(), old(h).stands(old(j).setup(), old(j).state()),
    ensures
        h.stands(j.setup(), j.state()), within(r, payload@, old(payload)@),
        left_by_receive(r, message@, payload@, old(payload)@, payload_left(old(j).setup(), old(j).state(), message@, old(payload)@),
            payload_reached(old(j).setup(), old(j).state(), message@, old(payload)@.len())),
        one_call(*j, *old(j), Call::Read { message: message@, room: old(payload)@.len() }, as_answer(r, payload@)),
        r is Err ==> j.state() == old(j).state() && left_alone(*h, *old(h), old(j).state()),
        // the objects for the transport keys are not touched before the last message
        old(j).state().pos + 1 < old(j).setup().pattern.messages.len() ==> h.cipherstates == old(h).cipherstates, read_only(*h, *old(h)),
        // the other objects of the host
        r is Ok ==> objects_after(*h, *old(h), old(j).setup(), old(j).state(), j.state()),
        r is Err ==> exists|k: int| 0 <= k <= present(old(j).setup(), old(j).state()).len() && (k == 0 || can_be_taken(old(j).setup(), old(j).state(), message@, k))
            && objects_left(*h, *old(h), old(j).setup(), old(j).state(), #[trigger] taken(old(j).setup(), old(j).state(), message@, k), token_before(old(j).setup(), old(j).state(), k), false),
{
    hide(objects_after);
    hide(objects_left);
    let ghost j0 = *old(j);
    let r = h.read_message(message, payload, Tracked(&mut *j));
    proof { one(*j, j0); reveal(super::handshakestate::payload_due); reveal(HandshakeState::mid); reveal(super::symmetricstate::SymmetricState::stands); }
    proof {
        if r is Ok { objects_meant(*h, *old(h), j0.setup(), j0.state(), j.state(), None, Draw::Not); }
        else { stopped_reading_meant(*h, *old(h), j0.setup(), j0.state(), message@); }
    }
    r
}

pub fn set_psk(h: &mut HandshakeState, location: usize, key: &[u8], Tracked(j): Tracked<&mut Journal>) -> (r: Result<(), Error>)
    requires old(j).inv(), old(h).stands(old(j).setup(), old(j).state()),
    ensures
        h.stands(j.setup(), j.state()), r matches Err(e) ==> refusal(e) is Some,
        one_call(*j, *old(j), Call::SetPsk { at: location as nat, psk: key@ }, as_done(r)),
        r is Err ==> *h == *old(h) && j.state() == old(j).state(), *h == (HandshakeState { psks: h.psks, ..*old(h) }),
{
    let ghost j0 = *old(j);
    let r = h.set_psk(location, key, Tracked(&mut *j));
    proof { one(*j, j0); }
    r
}

/// What the handshake shows of itself: the static key of the other party once it is known, the hash of the transcript, whose turn it is.
pub fn handshake_look(h: &HandshakeState, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>)
    -> (r: (Option<&[u8]>, &[u8], bool, bool, bool, bool, usize))
    requires h.stands(c, s),
    ensures
        r.0 is Some == s.rs is Some, r.0 matches Some(k) ==> s.rs == Some(k@), r.1@ == handshake_hash(c, s), r.2 == finished(c, s),
        r.3 == session::my_turn(c, s), r.4 == c.initiator, r.5 == keyed(s), r.6 == c.suite.dh.dhlen,
{
    proof { h.reads_as(c, s); reveal(HandshakeState::mid); }
    (h.get_remote_static(Ghost(c), Ghost(s)), h.get_handshake_hash(Ghost(c), Ghost(s)), h.is_handshake_finished(), h.is_my_turn(), h.is_initiator(), h.was_write_payload_encrypted(), h.dh_len())
}

/// Only a handshake that is finished gives a transport state.
pub fn into_transport_mode(h: HandshakeState, Tracked(j): Tracked<&mut Journal>) -> (r: Result<TransportState, Error>)
    requires old(j).inv(), h.stands(old(j).setup(), old(j).state()),
    ensures
        one_call(*j, *old(j), Call::IntoTransport, as_done(r)),
        match r {
            Ok(t) => {
                &&& t.stands(j.setup(), j.state()) && finished(old(j).setup(), old(j).state())
                &&& t.cipherstates == h.cipherstates && t.pattern == h.params.handshake.pattern && t.rs == h.rs && t.initiator == h.initiator
            },
            Err(e) => e == Error::State(StateProblem::HandshakeNotFinished) && !finished(old(j).setup(), old(j).state()),
        },
{
    let ghost j0 = *old(j);
    let r = h.into_transport_mode(Tracked(&mut *j));
    proof { converted(*j, j0, Call::IntoTransport, as_done(r)); if r is Err { errors(r->Err_0); } }
    r
}

pub fn into_stateless_transport_mode(h: HandshakeState, Tracked(j): Tracked<&mut Journal>) -> (r: Result<StatelessTransportState, Error>)
    requires old(j).inv(), h.stands(old(j).setup(), old(j).state()),
    ensures
        one_call(*j, *old(j), Call::IntoStateless, as_done(r)),
        match r {
            Ok(t) => {
                &&& t.stands(j.setup(), j.state()) && finished(old(j).setup(), old(j).state())
                &&& t.cipherstates.0.cipher == h.cipherstates.0.cipher && t.cipherstates.1.cipher == h.cipherstates.1.cipher
                &&& t.pattern == h.params.handshake.pattern && t.rs == h.rs && t.initiator == h.initiator
            },
            Err(e) => e == Error::State(StateProblem::HandshakeNotFinished) && !finished(old(j).setup(), old(j).state()),
        },
{
    let ghost j0 = *old(j);
    let r = h.into_stateless_transport_mode(Tracked(&mut *j));
    proof { converted(*j, j0, Call::IntoStateless, as_done(r)); if r is Err { errors(r->Err_0); } }
    r
}

/// The same, by the conversion of the type.
pub fn transport_try_from(h: HandshakeState, Tracked(j): Tracked<&mut Journal>) -> (r: Result<TransportState, Error>)
    requires old(j).inv(), h.stands(old(j).setup(), old(j).state()),
    ensures
        one_call(*j, *old(j), Call::IntoTransport, as_done(r)),
        match r {
            Ok(t) => {
                &&& t.stands(j.setup(), j.state()) && finished(old(j).setup(), old(j).state())
                &&& t.cipherstates == h.cipherstates && t.pattern == h.params.handshake.pattern && t.rs == h.rs && t.initiator == h.initiator
            },
            Err(e) => e == Error::State(StateProblem::HandshakeNotFinished) && !finished(old(j).setup(), old(j).state()),
        },
{
    let ghost j0 = *old(j);
    let r = TransportState::try_from(h, Tracked(&mut *j));
    proof { converted(*j, j0, Call::IntoTransport, as_done(r)); if r is Err { errors(r->Err_0); } }
    r
}

/// The same, by the conversion of the type.
pub fn stateless_try_from(h: HandshakeState, Tracked(j): Tracked<&mut Journal>) -> (r: Result<StatelessTransportState, Error>)
    requires old(j).inv(), h.stands(old(j).setup(), old(j).state()),
    ensures
        one_call(*j, *old(j), Call::IntoStateless, as_done(r)),
        match r {
            Ok(t) => {
                &&& t.stands(j.setup(), j.state()) && finished(old(j).setup(), old(j).state())
                &&& t.cipherstates.0.cipher == h.cipherstates.0.cipher && t.cipherstates.1.cipher == h.cipherstates.1.cipher
                &&& t.pattern == h.params.handshake.pattern && t.rs == h.rs && t.initiator == h.initiator
            },
            Err(e) => e == Error::State(StateProblem::HandshakeNotFinished) && !finished(old(j).setup(), old(j).state()),
        },
{
    let ghost j0 = *old(j);
    let r = StatelessTransportState::try_from(h, Tracked(&mut *j));
    proof { converted(*j, j0, Call::IntoStateless, as_done(r)); if r is Err { errors(r->Err_0); } }
    r
}

proof fn converted(j: Journal, j0: Journal, x: Call, a: Answer)
    requires j.did(j0, call(x, a)), x is IntoTransport || x is IntoStateless, a is Done || a is Refused, j0.state().phase is Handshake,
    ensures one_call(j, j0, x, a), a is Done == finished(j0.setup(), j0.state()), a matches Answer::Refused(e) ==> e is HandshakeNotFinished,
{
    one_plain(j, j0, call(x, a));
    let e = call(x, a);
    if a is Done { assert(!reason(j0.setup(), j0.state(), e, Refusal::HandshakeNotFinished)); }
}

proof fn errors(e: Error)
    ensures refusal(e) == Some(Refusal::HandshakeNotFinished) ==> e == Error::State(StateProblem::HandshakeNotFinished),
{
}

// ---- the transport phase ----

/// Sending, receiving and new keys change the keys and the counts, and nothing else in the object. What they are is in `stands`.
pub open spec fn same_transport(t: TransportState, t0: TransportState) -> bool { t == (TransportState { cipherstates: t.cipherstates, ..t0 }) }

pub open spec fn same_stateless(t: StatelessTransportState, t0: StatelessTransportState) -> bool { t == (StatelessTransportState { cipherstates: t.cipherstates, ..t0 }) }

pub fn send(t: &mut TransportState, payload: &[u8], message: &mut [u8], Tracked(j): Tracked<&mut Journal>) -> (r: Result<usize, Error>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()), payload@.len() <= isize::MAX,
    ensures
        t.stands(j.setup(), j.state()), same_transport(*t, *old(t)), r is Err ==> *t == *old(t), within(r, message@, old(message)@), left_by_send(r, message@, old(message)@),
        one_call(*j, *old(j), Call::Send { nonce: None, ad: seq![], payload: payload@, room: old(message)@.len() }, as_answer(r, message@)),
{
    let ghost j0 = *old(j);
    let r = t.write_message(payload, message, Tracked(&mut *j));
    proof { one(*j, j0); }
    r
}

pub fn send_with_additional_data(t: &mut TransportState, authtext: &[u8], payload: &[u8], message: &mut [u8], Tracked(j): Tracked<&mut Journal>)
    -> (r: Result<usize, Error>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()), payload@.len() <= isize::MAX,
    ensures
        t.stands(j.setup(), j.state()), same_transport(*t, *old(t)), r is Err ==> *t == *old(t), within(r, message@, old(message)@), left_by_send(r, message@, old(message)@),
        one_call(*j, *old(j), Call::Send { nonce: None, ad: authtext@, payload: payload@, room: old(message)@.len() }, as_answer(r, message@)),
{
    let ghost j0 = *old(j);
    let r = t.write_message_with_additional_data(authtext, payload, message, Tracked(&mut *j));
    proof { one(*j, j0); }
    r
}

pub fn receive(t: &mut TransportState, message: &[u8], payload: &mut [u8], Tracked(j): Tracked<&mut Journal>) -> (r: Result<usize, Error>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()),
    ensures
        t.stands(j.setup(), j.state()), same_transport(*t, *old(t)), r is Err ==> *t == *old(t), within(r, payload@, old(payload)@),
        left_by_receive(r, message@, payload@, old(payload)@, received(old(j).setup(), old(j).state(), None, seq![], message@, old(payload)@),
            message_reached(old(j).setup(), old(j).state(), None, message@, old(payload)@.len())),
        one_call(*j, *old(j), Call::Receive { nonce: None, ad: seq![], message: message@, room: old(payload)@.len() }, as_answer(r, payload@)),
{
    let ghost j0 = *old(j);
    let r = t.read_message(message, payload, Tracked(&mut *j));
    proof { one(*j, j0); }
    r
}

pub fn receive_with_additional_data(t: &mut TransportState, authtext: &[u8], message: &[u8], payload: &mut [u8], Tracked(j): Tracked<&mut Journal>)
    -> (r: Result<usize, Error>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()),
    ensures
        t.stands(j.setup(), j.state()), same_transport(*t, *old(t)), r is Err ==> *t == *old(t), within(r, payload@, old(payload)@),
        left_by_receive(r, message@, payload@, old(payload)@, received(old(j).setup(), old(j).state(), None, authtext@, message@, old(payload)@),
            message_reached(old(j).setup(), old(j).state(), None, message@, old(payload)@.len())),
        one_call(*j, *old(j), Call::Receive { nonce: None, ad: authtext@, message: message@, room: old(payload)@.len() }, as_answer(r, payload@)),
{
    let ghost j0 = *old(j);
    let r = t.read_message_with_additional_data(authtext, message, payload, Tracked(&mut *j));
    proof { one(*j, j0); }
    r
}

pub fn rekey_outgoing(t: &mut TransportState, Tracked(j): Tracked<&mut Journal>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()),
    ensures t.stands(j.setup(), j.state()), same_transport(*t, *old(t)), one_call(*j, *old(j), Call::RekeySending, Answer::Done),
{
    let ghost j0 = *old(j);
    t.rekey_outgoing(Tracked(&mut *j));
    proof { one_plain(*j, j0, rekey_call(true)); }
}

pub fn rekey_incoming(t: &mut TransportState, Tracked(j): Tracked<&mut Journal>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()),
    ensures t.stands(j.setup(), j.state()), same_transport(*t, *old(t)), one_call(*j, *old(j), Call::RekeyReceiving, Answer::Done),
{
    let ghost j0 = *old(j);
    t.rekey_incoming(Tracked(&mut *j));
    proof { one_plain(*j, j0, rekey_call(false)); }
}

/// Each key that is given is installed, the initiator's direction first, and nothing else is done.
pub open spec fn both(j: Journal, j0: Journal, initiator: Option<&[u8; CIPHERKEYLEN]>, responder: Option<&[u8; CIPHERKEYLEN]>) -> bool {
    match (initiator, responder) {
        (None, None) => j == j0,
        (Some(a), None) => one_call(j, j0, Call::Install { way: Way::ToResponder, key: a@ }, Answer::Done),
        (None, Some(b)) => one_call(j, j0, Call::Install { way: Way::ToInitiator, key: b@ }, Answer::Done),
        (Some(a), Some(b)) => exists|m: Journal| #[trigger] one_call(m, j0, Call::Install { way: Way::ToResponder, key: a@ }, Answer::Done)
            && one_call(j, m, Call::Install { way: Way::ToInitiator, key: b@ }, Answer::Done),
    }
}

proof fn both_done(j: Journal, j0: Journal, initiator: Option<&[u8; CIPHERKEYLEN]>, responder: Option<&[u8; CIPHERKEYLEN]>)
    requires super::transport_proof::installs(j, j0, match initiator { Some(k) => Some(k@), None => None }, match responder { Some(k) => Some(k@), None => None }),
    ensures both(j, j0, initiator, responder),
{
    match (initiator, responder) {
        (None, None) => {},
        (Some(a), None) => { one_plain(j, j0, install(Way::ToResponder, a@)); },
        (None, Some(b)) => { one_plain(j, j0, install(Way::ToInitiator, b@)); },
        (Some(a), Some(b)) => {
            let m = choose|m: Journal| #[trigger] m.did(j0, install(Way::ToResponder, a@)) && j.did(m, install(Way::ToInitiator, b@));
            one_plain(m, j0, install(Way::ToResponder, a@));
            one_plain(j, m, install(Way::ToInitiator, b@));
        },
    }
}

pub fn rekey_manually(t: &mut TransportState, initiator: Option<&[u8; CIPHERKEYLEN]>, responder: Option<&[u8; CIPHERKEYLEN]>, Tracked(j): Tracked<&mut Journal>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()),
    ensures t.stands(j.setup(), j.state()), same_transport(*t, *old(t)), both(*j, *old(j), initiator, responder),
{
    let ghost j0 = *old(j);
    t.rekey_manually(initiator, responder, Tracked(&mut *j));
    proof { both_done(*j, j0, initiator, responder); }
}

pub fn rekey_initiator_manually(t: &mut TransportState, key: &[u8; CIPHERKEYLEN], Tracked(j): Tracked<&mut Journal>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()),
    ensures t.stands(j.setup(), j.state()), same_transport(*t, *old(t)), one_call(*j, *old(j), Call::Install { way: Way::ToResponder, key: key@ }, Answer::Done),
{
    let ghost j0 = *old(j);
    t.rekey_initiator_manually(key, Tracked(&mut *j));
    proof { one_plain(*j, j0, install(Way::ToResponder, key@)); }
}

pub fn rekey_responder_manually(t: &mut TransportState, key: &[u8; CIPHERKEYLEN], Tracked(j): Tracked<&mut Journal>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()),
    ensures t.stands(j.setup(), j.state()), same_transport(*t, *old(t)), one_call(*j, *old(j), Call::Install { way: Way::ToInitiator, key: key@ }, Answer::Done),
{
    let ghost j0 = *old(j);
    t.rekey_responder_manually(key, Tracked(&mut *j));
    proof { one_plain(*j, j0, install(Way::ToInitiator, key@)); }
}

pub fn set_receiving_nonce(t: &mut TransportState, nonce: u64, Tracked(j): Tracked<&mut Journal>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()),
    ensures t.stands(j.setup(), j.state()), same_transport(*t, *old(t)), one_call(*j, *old(j), Call::SetReceivingNonce(nonce as nat), Answer::Done),
{
    let ghost j0 = *old(j);
    t.set_receiving_nonce(nonce, Tracked(&mut *j));
    proof { one_plain(*j, j0, call(Call::SetReceivingNonce(nonce as nat), Answer::Done)); }
}

pub fn transport_look(t: &TransportState, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>) -> (r: (Option<&[u8]>, u64, u64, bool))
    requires t.stands(c, s),
    ensures r.0 is Some == s.rs is Some, r.0 matches Some(k) ==> s.rs == Some(k@), r.1 == receiving(c, s).n, r.2 == sending(c, s).n, r.3 == c.initiator,
{
    (t.get_remote_static(Ghost(c), Ghost(s)), t.receiving_nonce(), t.sending_nonce(), t.is_initiator())
}

// ---- the transport phase with the application's nonces ----

pub fn stateless_send(t: &StatelessTransportState, nonce: u64, payload: &[u8], message: &mut [u8], Tracked(j): Tracked<&mut Journal>) -> (r: Result<usize, Error>)
    requires old(j).inv(), t.stands(old(j).setup(), old(j).state()), payload@.len() <= isize::MAX,
    ensures
        t.stands(j.setup(), j.state()), within(r, message@, old(message)@), left_by_send(r, message@, old(message)@),
        one_call(*j, *old(j), Call::Send { nonce: Some(nonce as nat), ad: seq![], payload: payload@, room: old(message)@.len() }, as_answer(r, message@)),
{
    let ghost j0 = *old(j);
    let r = t.write_message(nonce, payload, message, Tracked(&mut *j));
    proof { one(*j, j0); }
    r
}

pub fn stateless_send_with_additional_data(t: &StatelessTransportState, nonce: u64, authtext: &[u8], payload: &[u8], message: &mut [u8], Tracked(j): Tracked<&mut Journal>)
    -> (r: Result<usize, Error>)
    requires old(j).inv(), t.stands(old(j).setup(), old(j).state()), payload@.len() <= isize::MAX,
    ensures
        t.stands(j.setup(), j.state()), within(r, message@, old(message)@), left_by_send(r, message@, old(message)@),
        one_call(*j, *old(j), Call::Send { nonce: Some(nonce as nat), ad: authtext@, payload: payload@, room: old(message)@.len() }, as_answer(r, message@)),
{
    let ghost j0 = *old(j);
    let r = t.write_message_with_additional_data(nonce, authtext, payload, message, Tracked(&mut *j));
    proof { one(*j, j0); }
    r
}

pub fn stateless_receive(t: &StatelessTransportState, nonce: u64, message: &[u8], payload: &mut [u8], Tracked(j): Tracked<&mut Journal>) -> (r: Result<usize, Error>)
    requires old(j).inv(), t.stands(old(j).setup(), old(j).state()),
    ensures
        t.stands(j.setup(), j.state()), within(r, payload@, old(payload)@),
        left_by_receive(r, message@, payload@, old(payload)@, received(old(j).setup(), old(j).state(), Some(nonce as nat), seq![], message@, old(payload)@),
            message_reached(old(j).setup(), old(j).state(), Some(nonce as nat), message@, old(payload)@.len())),
        one_call(*j, *old(j), Call::Receive { nonce: Some(nonce as nat), ad: seq![], message: message@, room: old(payload)@.len() }, as_answer(r, payload@)),
{
    let ghost j0 = *old(j);
    let r = t.read_message(nonce, message, payload, Tracked(&mut *j));
    proof { one(*j, j0); }
    r
}

pub fn stateless_receive_with_additional_data(t: &StatelessTransportState, nonce: u64, authtext: &[u8], message: &[u8], payload: &mut [u8], Tracked(j): Tracked<&mut Journal>)
    -> (r: Result<usize, Error>)
    requires old(j).inv(), t.stands(old(j).setup(), old(j).state()),
    ensures
        t.stands(j.setup(), j.state()), within(r, payload@, old(payload)@),
        left_by_receive(r, message@, payload@, old(payload)@, received(old(j).setup(), old(j).state(), Some(nonce as nat), authtext@, message@, old(payload)@),
            message_reached(old(j).setup(), old(j).state(), Some(nonce as nat), message@, old(payload)@.len())),
        one_call(*j, *old(j), Call::Receive { nonce: Some(nonce as nat), ad: authtext@, message: message@, room: old(payload)@.len() }, as_answer(r, payload@)),
{
    let ghost j0 = *old(j);
    let r = t.read_message_with_additional_data(nonce, authtext, message, payload, Tracked(&mut *j));
    proof { one(*j, j0); }
    r
}

pub fn stateless_rekey_outgoing(t: &mut StatelessTransportState, Tracked(j): Tracked<&mut Journal>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()),
    ensures t.stands(j.setup(), j.state()), same_stateless(*t, *old(t)), one_call(*j, *old(j), Call::RekeySending, Answer::Done),
{
    let ghost j0 = *old(j);
    t.rekey_outgoing(Tracked(&mut *j));
    proof { one_plain(*j, j0, rekey_call(true)); }
}

pub fn stateless_rekey_incoming(t: &mut StatelessTransportState, Tracked(j): Tracked<&mut Journal>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()),
    ensures t.stands(j.setup(), j.state()), same_stateless(*t, *old(t)), one_call(*j, *old(j), Call::RekeyReceiving, Answer::Done),
{
    let ghost j0 = *old(j);
    t.rekey_incoming(Tracked(&mut *j));
    proof { one_plain(*j, j0, rekey_call(false)); }
}

pub fn stateless_rekey_manually(t: &mut StatelessTransportState, initiator: Option<&[u8; CIPHERKEYLEN]>, responder: Option<&[u8; CIPHERKEYLEN]>, Tracked(j): Tracked<&mut Journal>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()),
    ensures t.stands(j.setup(), j.state()), same_stateless(*t, *old(t)), both(*j, *old(j), initiator, responder),
{
    let ghost j0 = *old(j);
    t.rekey_manually(initiator, responder, Tracked(&mut *j));
    proof { both_done(*j, j0, initiator, responder); }
}

pub fn stateless_rekey_initiator_manually(t: &mut StatelessTransportState, key: &[u8; CIPHERKEYLEN], Tracked(j): Tracked<&mut Journal>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()),
    ensures t.stands(j.setup(), j.state()), same_stateless(*t, *old(t)), one_call(*j, *old(j), Call::Install { way: Way::ToResponder, key: key@ }, Answer::Done),
{
    let ghost j0 = *old(j);
    t.rekey_initiator_manually(key, Tracked(&mut *j));
    proof { one_plain(*j, j0, install(Way::ToResponder, key@)); }
}

pub fn stateless_rekey_responder_manually(t: &mut StatelessTransportState, key: &[u8; CIPHERKEYLEN], Tracked(j): Tracked<&mut Journal>)
    requires old(j).inv(), old(t).stands(old(j).setup(), old(j).state()),
    ensures t.stands(j.setup(), j.state()), same_stateless(*t, *old(t)), one_call(*j, *old(j), Call::Install { way: Way::ToInitiator, key: key@ }, Answer::Done),
{
    let ghost j0 = *old(j);
    t.rekey_responder_manually(key, Tracked(&mut *j));
    proof { one_plain(*j, j0, install(Way::ToInitiator, key@)); }
}

pub fn stateless_look(t: &StatelessTransportState, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>) -> (r: (Option<&[u8]>, bool))
    requires t.stands(c, s),
    ensures r.0 is Some == s.rs is Some, r.0 matches Some(k) ==> s.rs == Some(k@), r.1 == c.initiator,
{
    (t.get_remote_static(Ghost(c), Ghost(s)), t.is_initiator())
}

} // verus!
