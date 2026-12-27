//! snow/src/transportstate.rs.
use vstd::prelude::*;
use super::cipherstate::{CipherState, CipherStates};
use super::constants::{CIPHERKEYLEN, MAXDHLEN, MAXMSGLEN, TAGLEN};
use super::error::{refusal, Error, StateProblem};
use super::handshakestate::{answers, knows, left_by_read, setup_ok, HandshakeState};
use super::journal::Journal;
use super::params::patterns::{name_of, with_psk_flag, HandshakePattern};
use super::transport_proof::*;
use super::types::suite_ok;
use super::utils::{rest_kept, Toggle};
use crate::protocol::Noise::crypto::{maxnonce, Bytes};
use crate::protocol::Noise::pattern::base;
use crate::protocol::Noise::safety::*;
use crate::protocol::Noise::schedule::*;
use crate::protocol::Noise::session::*;

verus! {

/// A state machine encompassing the transport phase of a Noise session, using the two
/// `CipherState`s (for sending and receiving) that were spawned from the `SymmetricState`'s
/// `Split()` method, called after a handshake has been finished.
///
/// Also see: [the relevant Noise spec section](https://noiseprotocol.org/noise.html#the-handshakestate-object).
pub struct TransportState {
    pub cipherstates: CipherStates, // [port, T5]
    pub pattern: HandshakePattern, // [port, T5]
    pub pub_len: usize, // [port, T5]
    pub rs: Toggle<[u8; MAXDHLEN]>, // [port, T5]
    pub initiator: bool, // [port, T5]
}

impl TransportState {
    /// The two directions have the keys and the counts of the model.
    pub open spec fn stands(self, c: Setup, s: State) -> bool {
        &&& setup_ok(c) && holds(c, s) && s.phase is Transport && s.channels is Some
        &&& self.cipherstates.0.stands(c, s.channels.unwrap().0) && self.cipherstates.1.stands(c, s.channels.unwrap().1)
        &&& self.initiator == c.initiator && base(name_of(self.pattern)).oneway == c.pattern.oneway
        &&& self.pub_len == c.suite.dh.publen && knows(self.rs, s.rs, c.suite.dh.publen)
    }

    /// It takes over what the handshake had.
    pub open spec fn made_of(self, h: HandshakeState) -> bool {
        self.cipherstates == h.cipherstates && self.pattern == h.params.handshake.pattern && self.rs == h.rs && self.initiator == h.initiator
    }

    /// A message that is sent or received changes a count, and one that is refused changes nothing.
    pub open spec fn counted(self, old: Self, done: bool) -> bool { self.same_session(old) && (!done ==> self == old) }

    /// Only the keys and the counts may be others.
    pub open spec fn same_session(self, old: Self) -> bool { self == (Self { cipherstates: self.cipherstates, ..old }) }

    pub fn new(handshake: HandshakeState, Tracked(j): Tracked<&mut Journal>) -> (r: Result<Self, Error>)
        requires old(j).inv(), handshake.stands(old(j).setup(), old(j).state()),
        ensures
            match r {
                Ok(t) => t.stands(j.setup(), j.state()) && t.made_of(handshake) && j.did(*old(j), call(Call::IntoTransport, Answer::Done)),
                Err(e) => refusal(e) is Some && j.did(*old(j), call(Call::IntoTransport, Answer::Refused(refusal(e).unwrap()))),
            },
    {
        proof { reveal(HandshakeState::mid); }
        if !handshake.is_handshake_finished() {
            proof { plain(j, call(Call::IntoTransport, Answer::Refused(Refusal::HandshakeNotFinished))); }
            return Err(StateProblem::HandshakeNotFinished.into());
        }

        let pub_len = handshake.pub_len();
        let HandshakeState { cipherstates, params, rs, initiator, .. } = handshake;
        let pattern = params.handshake.pattern;
        proof {
            with_psk_flag(name_of(pattern), params.handshake.modifiers.list@);
            plain(j, call(Call::IntoTransport, Answer::Done));
        }

        Ok(TransportState { cipherstates, pattern, pub_len, rs, initiator })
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
        proof { reveal(suite_ok); }
        match self.rs.get() { // [port, T4]
            Some(rs) => Some(&rs[..self.pub_len]),
            None => None,
        }
    }

    /// Construct a message from `plaintext`, and write it to the `message`
    /// buffer.
    ///
    /// Returns the number of bytes written to `message`.
    ///
    /// # Errors
    ///
    /// Will result in `Error::Input` if the size of the output exceeds the max
    /// message length in the Noise Protocol (65535 bytes).
    pub fn write_message(&mut self, payload: &[u8], message: &mut [u8], Tracked(j): Tracked<&mut Journal>) -> (r: Result<usize, Error>)
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()), payload@.len() <= isize::MAX,
        ensures
            self.stands(j.setup(), j.state()), j.did(*old(j), j.last()), message@.len() == old(message)@.len(),
            j.last().call == (Call::Send { nonce: None, ad: Seq::empty(), payload: payload@, room: old(message)@.len() }), answers(r, message@, j.last().answer),
            r matches Ok(n) ==> rest_kept(message@, old(message)@, n as int), r is Err ==> message@ == old(message)@, self.counted(*old(self), r is Ok),
    {
        let none = [0_u8; 0]; // [port, T4]
        proof { assert(none@ =~= Seq::empty()); }
        self.write_message_with_additional_data(&none, payload, message, Tracked(j))
    }

    /// Construct a message from `plaintext`, and write it to the `message`
    /// buffer. Additionally, the contents of `authtext` will be mixed into the
    /// authentication tag, such that the receiving side will also need to
    /// include it successful decryption and authentication.
    ///
    /// Returns the number of bytes written to `message`.
    ///
    /// # Errors
    ///
    /// Will result in `Error::Input` if the size of the output exceeds the max
    /// message length in the Noise Protocol (65535 bytes).
    pub fn write_message_with_additional_data(
        &mut self,
        authtext: &[u8],
        plaintext: &[u8],
        message: &mut [u8],
        Tracked(j): Tracked<&mut Journal>,
    ) -> (r: Result<usize, Error>)
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()), plaintext@.len() <= isize::MAX,
        ensures
            self.stands(j.setup(), j.state()), j.did(*old(j), j.last()), message@.len() == old(message)@.len(),
            j.last().call == (Call::Send { nonce: None, ad: authtext@, payload: plaintext@, room: old(message)@.len() }), answers(r, message@, j.last().answer),
            r matches Ok(n) ==> rest_kept(message@, old(message)@, n as int), r is Err ==> message@ == old(message)@, self.counted(*old(self), r is Ok),
    {
        let ghost j0 = *j;
        let ghost c = j.setup();
        let ghost s = j.state();
        let ghost sent = Call::Send { nonce: None, ad: authtext@, payload: plaintext@, room: message@.len() };
        if !self.initiator && self.pattern.is_oneway() {
            proof { plain(j, call(sent, Answer::Refused(Refusal::OneWay))); }
            return Err(StateProblem::OneWay.into());
        } else if plaintext.len() + TAGLEN > MAXMSGLEN || plaintext.len() + TAGLEN > message.len() {
            proof { plain(j, call(sent, Answer::Refused(Refusal::Input))); }
            return Err(Error::Input);
        }

        let cipher =
            if self.initiator { &mut self.cipherstates.0 } else { &mut self.cipherstates.1 };
        proof { if cipher.n < maxnonce() { send_begins(j, None, authtext@, plaintext@, message@.len()); } }
        let r = cipher.encrypt_ad(authtext, plaintext, message, Tracked(j), Ghost(send_place(j0, None, authtext@, plaintext@, message@.len())), Ghost(sending(c, s).key)); // [port, T1]
        proof {
            if r is Ok { send_ends(j, j0, None, authtext@, plaintext@, message@.len()); }
            else { plain(j, call(sent, Answer::Refused(Refusal::Exhausted))); }
        }
        r
    }

    /// Read a noise message from `message` and write the payload to the `payload` buffer.
    ///
    /// Returns the number of bytes written to `payload`.
    ///
    /// # Errors
    /// Will result in `Error::Input` if the message is more than 65535 bytes.
    ///
    /// Will result in `Error::Decrypt` if the contents couldn't be decrypted and/or the
    /// authentication tag didn't verify.
    ///
    /// Will result in `StateProblem::Exhausted` if the max nonce overflows.
    pub fn read_message(&mut self, message: &[u8], payload: &mut [u8], Tracked(j): Tracked<&mut Journal>) -> (r: Result<usize, Error>)
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()),
        ensures
            self.stands(j.setup(), j.state()), j.did(*old(j), j.last()), payload@.len() == old(payload)@.len(),
            j.last().call == (Call::Receive { nonce: None, ad: Seq::empty(), message: message@, room: old(payload)@.len() }), answers(r, payload@, j.last().answer),
            left_by_read(r, message@, payload@, old(payload)@, left_of_received(old(j).setup(), old(j).state(), None, Seq::empty(), message@, old(payload)@),
                receive_due(old(j).setup(), old(j).state(), None, message@, old(payload)@)),
            self.counted(*old(self), r is Ok),
    {
        let none = [0_u8; 0]; // [port, T4]
        proof { assert(none@ =~= Seq::empty()); }
        self.read_message_with_additional_data(&none, message, payload, Tracked(j))
    }

    /// Read a noise message from `message` and write the payload to the
    /// `payload` buffer. Additionally, the contents of `authtext` will be mixed
    /// into the authentication tag, and must match the `authtext` provided
    /// during encryption.
    ///
    /// Returns the number of bytes written to `payload`.
    ///
    /// # Errors
    /// Will result in `Error::Input` if the message is more than 65535
    /// bytes.
    ///
    /// Will result in `Error::Decrypt` if the contents couldn't be decrypted
    /// and/or the authentication tag didn't verify.
    ///
    /// Will result in `StateProblem::Exhausted` if the max nonce overflows.
    pub fn read_message_with_additional_data(
        &mut self,
        authtext: &[u8],
        plaintext: &[u8],
        payload: &mut [u8],
        Tracked(j): Tracked<&mut Journal>,
    ) -> (r: Result<usize, Error>)
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()),
        ensures
            self.stands(j.setup(), j.state()), j.did(*old(j), j.last()), payload@.len() == old(payload)@.len(),
            j.last().call == (Call::Receive { nonce: None, ad: authtext@, message: plaintext@, room: old(payload)@.len() }), answers(r, payload@, j.last().answer),
            left_by_read(r, plaintext@, payload@, old(payload)@, left_of_received(old(j).setup(), old(j).state(), None, authtext@, plaintext@, old(payload)@),
                receive_due(old(j).setup(), old(j).state(), None, plaintext@, old(payload)@)),
            self.counted(*old(self), r is Ok),
    {
        let ghost c = j.setup();
        let ghost s = j.state();
        let ghost got = Call::Receive { nonce: None, ad: authtext@, message: plaintext@, room: payload@.len() };
        if plaintext.len() > MAXMSGLEN {
            proof { plain(j, call(got, Answer::Refused(Refusal::Input))); }
            Err(Error::Input)
        } else if self.initiator && self.pattern.is_oneway() {
            proof { plain(j, call(got, Answer::Refused(Refusal::OneWay))); }
            Err(StateProblem::OneWay.into())
        } else {
            let cipher =
                if self.initiator { &mut self.cipherstates.1 } else { &mut self.cipherstates.0 };
            proof { reveal(suite_ok); }
            let r = cipher.decrypt_ad(authtext, plaintext, payload); // [port, T1]
            proof {
                if r is Ok { plain(j, call(got, Answer::Octets(payload@.take(r->Ok_0 as int)))); }
                else { plain(j, call(got, Answer::Refused(refusal(r->Err_0).unwrap()))); }
            }
            r
        }
    }

    /// Generate a new key for the egress symmetric cipher according to Section 4.2
    /// of the Noise Specification. Synchronizing timing of rekey between initiator and
    /// responder is the responsibility of the application, as described in Section 11.3
    /// of the Noise Specification.
    pub fn rekey_outgoing(&mut self, Tracked(j): Tracked<&mut Journal>)
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()),
        ensures self.stands(j.setup(), j.state()), self.same_session(*old(self)), j.did(*old(j), rekey_call(true)),
    {
        let ghost j0 = *j;
        let ghost at = super::journal::At { old: j0, e: rekey_call(true), made: seq![] };
        let ghost k = sending(j.setup(), j.state()).key;
        proof { rekey_begins(j, true); }
        if self.initiator {
            self.cipherstates.rekey_initiator(Tracked(j), Ghost(at), Ghost(k));
        } else {
            self.cipherstates.rekey_responder(Tracked(j), Ghost(at), Ghost(k));
        }
        proof { rekey_ends(j, j0, true); }
    }

    /// Generate a new key for the ingress symmetric cipher according to Section 4.2
    /// of the Noise Specification. Synchronizing timing of rekey between initiator and
    /// responder is the responsibility of the application, as described in Section 11.3
    /// of the Noise Specification.
    pub fn rekey_incoming(&mut self, Tracked(j): Tracked<&mut Journal>)
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()),
        ensures self.stands(j.setup(), j.state()), self.same_session(*old(self)), j.did(*old(j), rekey_call(false)),
    {
        let ghost j0 = *j;
        let ghost at = super::journal::At { old: j0, e: rekey_call(false), made: seq![] };
        let ghost k = receiving(j.setup(), j.state()).key;
        proof { rekey_begins(j, false); }
        if self.initiator {
            self.cipherstates.rekey_responder(Tracked(j), Ghost(at), Ghost(k));
        } else {
            self.cipherstates.rekey_initiator(Tracked(j), Ghost(at), Ghost(k));
        }
        proof { rekey_ends(j, j0, false); }
    }

    /// Set a new key for the one or both of the initiator-egress and responder-egress symmetric ciphers.
    pub fn rekey_manually(
        &mut self,
        initiator: Option<&[u8; CIPHERKEYLEN]>,
        responder: Option<&[u8; CIPHERKEYLEN]>,
        Tracked(j): Tracked<&mut Journal>,
    )
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()),
        ensures
            self.stands(j.setup(), j.state()), self.same_session(*old(self)), j.inv(),
            installs(*j, *old(j), match initiator { Some(k) => Some(k@), None => None }, match responder { Some(k) => Some(k@), None => None }),
    {
        if let Some(key) = initiator {
            self.rekey_initiator_manually(key, Tracked(j));
        }
        let ghost m = *j;
        if let Some(key) = responder {
            self.rekey_responder_manually(key, Tracked(j));
        }
        proof {
            if initiator is Some && responder is Some {
                assert(m.did(*old(j), install(Way::ToResponder, initiator.unwrap()@)));
            }
        }
    }

    /// Set a new key for the initiator-egress symmetric cipher.
    pub fn rekey_initiator_manually(&mut self, key: &[u8; CIPHERKEYLEN], Tracked(j): Tracked<&mut Journal>)
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()),
        ensures self.stands(j.setup(), j.state()), self.same_session(*old(self)), j.did(*old(j), install(Way::ToResponder, key@)),
    {
        self.cipherstates.rekey_initiator_manually(key);
        proof { plain(j, install(Way::ToResponder, key@)); }
    }

    /// Set a new key for the responder-egress symmetric cipher.
    pub fn rekey_responder_manually(&mut self, key: &[u8; CIPHERKEYLEN], Tracked(j): Tracked<&mut Journal>)
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()),
        ensures self.stands(j.setup(), j.state()), self.same_session(*old(self)), j.did(*old(j), install(Way::ToInitiator, key@)),
    {
        self.cipherstates.rekey_responder_manually(key);
        proof { plain(j, install(Way::ToInitiator, key@)); }
    }

    /// Set the forthcoming *inbound* nonce value. Useful for using noise on lossy transports.
    pub fn set_receiving_nonce(&mut self, nonce: u64, Tracked(j): Tracked<&mut Journal>)
        requires old(j).inv(), old(self).stands(old(j).setup(), old(j).state()),
        ensures self.stands(j.setup(), j.state()), self.same_session(*old(self)), j.did(*old(j), call(Call::SetReceivingNonce(nonce as nat), Answer::Done)),
    {
        if self.initiator {
            self.cipherstates.1.set_nonce(nonce);
        } else {
            self.cipherstates.0.set_nonce(nonce);
        }
        proof { plain(j, call(Call::SetReceivingNonce(nonce as nat), Answer::Done)); }
    }

    /// Get the forthcoming inbound nonce value.
    ///
    /// # Errors
    ///
    /// Will result in `Error::State` if not in transport mode.
    pub fn receiving_nonce(&self) -> (r: u64)
        ensures forall|c: Setup, s: State| #[trigger] self.stands(c, s) ==> r == receiving(c, s).n,
    {
        if self.initiator {
            self.cipherstates.1.nonce()
        } else {
            self.cipherstates.0.nonce()
        }
    }

    /// Get the forthcoming outbound nonce value.
    ///
    /// # Errors
    ///
    /// Will result in `Error::State` if not in transport mode.
    pub fn sending_nonce(&self) -> (r: u64)
        ensures forall|c: Setup, s: State| #[trigger] self.stands(c, s) ==> r == sending(c, s).n,
    {
        if self.initiator {
            self.cipherstates.0.nonce()
        } else {
            self.cipherstates.1.nonce()
        }
    }

    /// Check if this session was started with the "initiator" role.
    pub fn is_initiator(&self) -> (r: bool)
        ensures r == self.initiator,
    {
        self.initiator
    }
}

// [port, T6]
impl TransportState {
    // [port, T4] `old` is a word of Verus
    pub fn try_from(handshake: HandshakeState, Tracked(j): Tracked<&mut Journal>) -> (r: Result<Self, Error>)
        requires old(j).inv(), handshake.stands(old(j).setup(), old(j).state()),
        ensures
            match r {
                Ok(t) => t.stands(j.setup(), j.state()) && t.made_of(handshake) && j.did(*old(j), call(Call::IntoTransport, Answer::Done)),
                Err(e) => refusal(e) is Some && j.did(*old(j), call(Call::IntoTransport, Answer::Refused(refusal(e).unwrap()))),
            },
    {
        TransportState::new(handshake, Tracked(j))
    }
}

} // verus!
