//! snow/src/builder.rs. `generate_keypair` is not ported: it makes a static key for the application, outside any session.
use vstd::prelude::*;
use vstd::utf8::encode_utf8;
use super::cipherstate::{CipherState, CipherStates};
use super::constants::{MAXDHLEN, PSKLEN};
use super::error::{Error, InitStage, Prerequisite};
use super::handshakestate::{psks_of, HandshakeState};
use super::journal::Journal;
use super::params::patterns::{has_static, name_of, no_problem, with_psk_flag};
use super::params::NoiseParams;
use super::resolvers::{BoxedCryptoResolver, CryptoResolver};
use super::symmetricstate::last_hashed;
use super::types::spent;
use super::utils::Toggle;
use crate::protocol::Noise::crypto::{Bytes, Pair, Suite};
use crate::protocol::Noise::pattern::base;
use crate::protocol::Noise::session::*;

verus! {

/// The maximum number of PSKs we will allocate for.
pub const MAX_PSKS: usize = 10;

/// Generates a [`HandshakeState`] and also validates that all the prerequisites for
/// the given parameters are satisfied.
pub struct Builder<'builder> {
    pub params: NoiseParams, // [port, T5]
    pub resolver: BoxedCryptoResolver, // [port, T5]
    pub s: Option<&'builder [u8]>, // [port, T5]
    pub e_fixed: Option<&'builder [u8]>, // [port, T5]
    pub rs: Option<&'builder [u8]>, // [port, T5]
    pub psks: [Option<&'builder [u8; 32]>; MAX_PSKS], // [port, T5]
    pub plog: Option<&'builder [u8]>, // [port, T5]
}

/// What the builder was told, in octets.
pub ghost struct Wishes {
    pub s: Option<Bytes>,
    pub fixed_e: Option<Bytes>,
    pub rs: Option<Bytes>,
    pub prologue: Option<Bytes>,
    pub psks: Seq<Option<Bytes>>,
}

pub open spec fn octets_of(k: Option<&[u8]>) -> Option<Bytes> { match k { Some(b) => Some(b@), None => None } }

/// The functions that the parameters name.
pub open spec fn suite_for(resolver: BoxedCryptoResolver, params: NoiseParams) -> Suite {
    Suite { dh: resolver.dh_fns(params.dh), cipher: resolver.cipher_fns(params.cipher), hash: resolver.hash_fns(params.hash) }
}

/// The key pair of a private key.
pub open spec fn pair_of(suite: Suite, k: Option<Bytes>) -> Option<Pair> {
    match k { Some(b) => Some(Pair { private: b, public: (suite.dh.public)(b) }), None => None }
}

/// The session that is asked for.
pub open spec fn setup_for(resolver: BoxedCryptoResolver, params: NoiseParams, w: Wishes, initiator: bool) -> Setup {
    let suite = suite_for(resolver, params);
    Setup {
        suite,
        name: encode_utf8(params.name@),
        prologue: match w.prologue { Some(b) => b, None => Seq::empty() },
        pattern: params.handshake.chosen().unwrap(),
        initiator,
        s: pair_of(suite, w.s),
        rs: w.rs,
        fixed_e: pair_of(suite, w.fixed_e),
        psks: w.psks,
        rng: resolver.rng_source(),
        ledger: resolver.ledger(),
    }
}

/// `e` is a true reason not to build it.
pub open spec fn unfit(resolver: BoxedCryptoResolver, params: NoiseParams, w: Wishes, initiator: bool, e: Error) -> bool {
    let h = base(name_of(params.handshake.pattern));
    let dh = resolver.dh_fns(params.dh);
    match e {
        Error::Prereq(Prerequisite::LocalPrivateKey) => w.s is None && has_static(h, initiator),
        Error::Prereq(Prerequisite::RemotePublicKey) => w.rs is None && (if initiator { h.pre_responder } else { h.pre_initiator }).len() > 0,
        Error::Init(InitStage::GetRngImpl) => !resolver.has_rng(),
        Error::Init(InitStage::GetCipherImpl) => !resolver.has_cipher(params.cipher),
        Error::Init(InitStage::GetHashImpl) => !resolver.has_hash(params.hash),
        Error::Init(InitStage::GetDhImpl) => !resolver.has_dh(params.dh),
        Error::Init(InitStage::ValidateKeyLengths) => {
            ||| w.s matches Some(k) && k.len() != dh.privlen
            ||| w.fixed_e matches Some(k) && (k.len() != dh.privlen || k.len() > MAXDHLEN)
            ||| w.rs matches Some(k) && k.len() != dh.publen
        },
        Error::Pattern(q) => params.handshake.problem() == Some(q),
        _ => false,
    }
}

impl<'builder> Builder<'builder> {
    pub open spec fn wishes(self) -> Wishes {
        Wishes {
            s: octets_of(self.s), fixed_e: octets_of(self.e_fixed), rs: octets_of(self.rs), prologue: octets_of(self.plog),
            psks: Seq::new(10, |i: int| match self.psks@[i] { Some(k) => Some(k@), None => None }),
        }
    }

    pub open spec fn setup(self, initiator: bool) -> Setup { setup_for(self.resolver, self.params, self.wishes(), initiator) }

    pub fn with_resolver(params: NoiseParams, resolver: BoxedCryptoResolver) -> (r: Self)
        ensures
            r.params == params, r.resolver == resolver, r.s is None, r.e_fixed is None, r.rs is None, r.plog is None,
            forall|i: int| 0 <= i < 10 ==> #[trigger] r.psks@[i] is None,
    {
        Builder { params, resolver, s: None, e_fixed: None, rs: None, plog: None, psks: [None; 10] }
    }

    /// Specify a PSK (only used with `NoisePSK` base parameter)
    ///
    /// # Errors
    /// * `InitError(InitStage::ValidatePskPosition)` if the location is a number larger than
    ///   allowed.
    /// * `InitError(InitStage::ParameterOverwrite)` if this method has been called previously.
    pub fn psk(mut self, location: u8, key: &'builder [u8; PSKLEN]) -> (r: Result<Self, Error>)
        ensures
            match r {
                Ok(x) => location < 10 && self.psks@[location as int] is None && x.psks@ == self.psks@.update(location as int, Some(key)) && x == (Builder { psks: x.psks, ..self }),
                Err(e) => if location >= 10 { e == Error::Init(InitStage::ValidatePskPosition) } else { self.psks@[location as int] is Some && e == Error::Init(InitStage::ParameterOverwrite) },
            },
    {
        let index = usize::from(location);
        if index >= MAX_PSKS {
            Err(InitStage::ValidatePskPosition.into())
        } else if self.psks[index].is_some() {
            Err(InitStage::ParameterOverwrite.into())
        } else {
            self.psks[index] = Some(key);
            Ok(self)
        }
    }

    /// Your static private key (can be generated with [`generate_keypair()`]).
    ///
    /// [`generate_keypair()`]: #method.generate_keypair
    ///
    /// # Errors
    /// * `InitError(InitStage::ParameterOverwrite)` if this method has been called previously.
    pub fn local_private_key(mut self, key: &'builder [u8]) -> (r: Result<Self, Error>)
        ensures match r { Ok(x) => self.s is None && x == (Builder { s: Some(key), ..self }), Err(e) => self.s is Some && e == Error::Init(InitStage::ParameterOverwrite) },
    {
        if self.s.is_some() {
            Err(InitStage::ParameterOverwrite.into())
        } else {
            self.s = Some(key);
            Ok(self)
        }
    }

    pub fn fixed_ephemeral_key_for_testing_only(mut self, key: &'builder [u8]) -> (r: Self)
        ensures r == (Builder { e_fixed: Some(key), ..self }),
    {
        self.e_fixed = Some(key);
        self
    }

    /// Arbitrary data to be hashed in to the handshake hash value.
    ///
    /// This may only be set once
    ///
    /// # Errors
    /// * `InitError(InitStage::ParameterOverwrite)` if this method has been called previously.
    pub fn prologue(mut self, key: &'builder [u8]) -> (r: Result<Self, Error>)
        ensures match r { Ok(x) => self.plog is None && x == (Builder { plog: Some(key), ..self }), Err(e) => self.plog is Some && e == Error::Init(InitStage::ParameterOverwrite) },
    {
        if self.plog.is_some() {
            Err(InitStage::ParameterOverwrite.into())
        } else {
            self.plog = Some(key);
            Ok(self)
        }
    }

    /// The responder's static public key.
    ///
    /// # Errors
    /// * `InitError(InitStage::ParameterOverwrite)` if this method has been called previously.
    pub fn remote_public_key(mut self, pub_key: &'builder [u8]) -> (r: Result<Self, Error>)
        ensures match r { Ok(x) => self.rs is None && x == (Builder { rs: Some(pub_key), ..self }), Err(e) => self.rs is Some && e == Error::Init(InitStage::ParameterOverwrite) },
    {
        if self.rs.is_some() {
            Err(InitStage::ParameterOverwrite.into())
        } else {
            self.rs = Some(pub_key);
            Ok(self)
        }
    }

    /// Build a [`HandshakeState`] for the side who will initiate the handshake (send the first message)
    ///
    /// # Errors
    /// * `InitError(InitStage::GetRngImpl)` if the RNG implementation failed to resolve.
    /// * `InitError(InitStage::GetDhImpl)` if the DH implementation failed to resolve.
    pub fn build_initiator(self, Tracked(j): Tracked<&mut Journal>) -> (r: Result<HandshakeState, Error>)
        requires self.resolver.sound(), old(j).inv(), old(j).state() == initial(), old(j).setup() == self.setup(true),
        ensures self.built(true, *old(j), *j, r),
    {
        self.build(true, Tracked(j))
    }

    /// Build a [`HandshakeState`] for the side who will be responder (receive the first message)
    ///
    /// # Errors
    /// An `InitError(InitStage)` variant will be returned for various issues in the building of a
    /// usable `HandshakeState`. See `InitStage` for further details.
    pub fn build_responder(self, Tracked(j): Tracked<&mut Journal>) -> (r: Result<HandshakeState, Error>)
        requires self.resolver.sound(), old(j).inv(), old(j).state() == initial(), old(j).setup() == self.setup(false),
        ensures self.built(false, *old(j), *j, r),
    {
        self.build(false, Tracked(j))
    }

    /// The objects of the host are as the resolver gave them, but for the key pairs that were asked for: a key that is not used for what
    /// it is for is in none of the others.
    pub open spec fn as_supplied(self, h: HandshakeState) -> bool {
        let x = h.symmetricstate.cipherstate;
        &&& self.resolver.fresh_rng(h.rng) && !h.e.on
        &&& self.s is None ==> self.resolver.fresh_dh(self.params.dh, h.s.inner)
        &&& self.e_fixed is None ==> self.resolver.fresh_dh(self.params.dh, h.e.inner)
        &&& self.resolver.fresh_cipher(self.params.cipher, x.cipher) && x.n == 0 && !x.has_key
        &&& self.resolver.fresh_cipher(self.params.cipher, h.cipherstates.0.cipher) && h.cipherstates.0.n == 0 && !h.cipherstates.0.has_key
        &&& self.resolver.fresh_cipher(self.params.cipher, h.cipherstates.1.cipher) && h.cipherstates.1.n == 0 && !h.cipherstates.1.has_key
    }

    /// The session has started as described, or nothing is recorded.
    pub open spec fn built(self, initiator: bool, j0: Journal, j: Journal, r: Result<HandshakeState, Error>) -> bool {
        match r {
            Ok(h) => {
                &&& h.stands(j.setup(), j.state()) && j.setup() == self.setup(initiator) && h.params == self.params
                &&& j.did(j0, Event { call: Call::Start, draw: Draw::Not, answer: Answer::Done })
                &&& self.params.handshake.chosen() is Some && can_start(self.setup(initiator))
                &&& forall|e: Error| !#[trigger] unfit(self.resolver, self.params, self.wishes(), initiator, e)
                &&& self.as_supplied(h) && spent(h.symmetricstate.hasher.data(), last_hashed(j.setup(), j.state()))
            },
            Err(e) => j == j0 && unfit(self.resolver, self.params, self.wishes(), initiator, e),
        }
    }

    #[verifier::spinoff_prover]
    fn build(self, initiator: bool, Tracked(j): Tracked<&mut Journal>) -> (r: Result<HandshakeState, Error>)
        requires self.resolver.sound(), old(j).inv(), old(j).state() == initial(), old(j).setup() == self.setup(initiator),
        ensures self.built(initiator, *old(j), *j, r),
    {
        let ghost c = j.setup();
        if self.s.is_none() && self.params.handshake.pattern.needs_local_static_key(initiator) {
            return Err(Prerequisite::LocalPrivateKey.into());
        }

        if self.rs.is_none() && self.params.handshake.pattern.need_known_remote_pubkey(initiator) {
            return Err(Prerequisite::RemotePublicKey.into());
        }

        let rng = self.resolver.resolve_rng().ok_or(InitStage::GetRngImpl)?;
        let cipher =
            self.resolver.resolve_cipher(&self.params.cipher).ok_or(InitStage::GetCipherImpl)?;
        let hash = self.resolver.resolve_hash(&self.params.hash).ok_or(InitStage::GetHashImpl)?;
        let mut s_dh = self.resolver.resolve_dh(&self.params.dh).ok_or(InitStage::GetDhImpl)?;
        let mut e_dh = self.resolver.resolve_dh(&self.params.dh).ok_or(InitStage::GetDhImpl)?;
        let cipher1 =
            self.resolver.resolve_cipher(&self.params.cipher).ok_or(InitStage::GetCipherImpl)?;
        let cipher2 =
            self.resolver.resolve_cipher(&self.params.cipher).ok_or(InitStage::GetCipherImpl)?;
        let handshake_cipherstate = CipherState::new(cipher);
        let cipherstates = CipherStates::new(CipherState::new(cipher1), CipherState::new(cipher2))?;

        if match self.s { Some(k) => k.len() != s_dh.priv_len(), None => false } { // [port, T4]
            return Err(InitStage::ValidateKeyLengths.into());
        }
        if match self.e_fixed { Some(k) => k.len() != e_dh.priv_len() || k.len() > MAXDHLEN, None => false } { // [port, T4]
            return Err(InitStage::ValidateKeyLengths.into());
        }
        if match self.rs { Some(k) => k.len() != s_dh.pub_len(), None => false } { // [port, T4]
            return Err(InitStage::ValidateKeyLengths.into());
        }

        let s = match self.s {
            Some(k) => {
                (*s_dh).set(k);
                Toggle::on(s_dh)
            },
            None => Toggle::off(s_dh),
        };

        if let Some(fixed_k) = self.e_fixed {
            (*e_dh).set(fixed_k);
        }
        let e = Toggle::off(e_dh);

        let mut rs_buf = [0_u8; MAXDHLEN];
        let rs = match self.rs {
            Some(v) => {
                rs_buf[..v.len()].copy_from_slice(v);
                proof { assert(rs_buf@.take(v@.len() as int) =~= v@); }
                Toggle::on(rs_buf)
            },
            None => Toggle::off(rs_buf),
        };

        let re = Toggle::off([0_u8; MAXDHLEN]);

        let mut psks = [None::<[u8; PSKLEN]>; 10];
        let mut i = 0; // [port, T2]
        while i < self.psks.len() // [port, T2]
            invariant
                self.psks@.len() == 10, psks@.len() == 10, i <= 10,
                forall|k: int| 0 <= k < i ==> #[trigger] psks_of(psks@)[k] == match self.psks@[k] { Some(x) => Some(x@), None => None },
                forall|k: int| i <= k < 10 ==> #[trigger] psks@[k] is None,
            decreases 10 - i,
        {
            let ghost before = psks@;
            if let Some(key) = self.psks[i] { // [port, T2]
                if key.len() != PSKLEN {
                    return Err(InitStage::ValidatePskLengths.into());
                }
                let mut k = [0_u8; PSKLEN];
                k.copy_from_slice(key);
                proof { assert(k@ =~= key@); }
                psks[i] = Some(k);
            }
            proof {
                assert(psks@[i as int] is None ==> self.psks@[i as int] is None);
                assert forall|k: int| 0 <= k < i + 1 implies #[trigger] psks_of(psks@)[k] == match self.psks@[k] { Some(x) => Some(x@), None => None } by {
                    if k < i { assert(psks_of(before)[k] == psks_of(psks@)[k]); }
                }
            }
            i += 1; // [port, T2]
        }

        let none = [0_u8; 0]; // [port, T4]
        let prologue = match self.plog { Some(plog) => plog, None => &none }; // [port, T4]
        proof {
            assert(none@ =~= Seq::empty());
            assert(psks_of(psks@) =~= c.psks);
            no_problem(name_of(self.params.handshake.pattern), self.params.handshake.modifiers.list@);
            if self.params.handshake.chosen() is Some { with_psk_flag(name_of(self.params.handshake.pattern), self.params.handshake.modifiers.list@); }
            assert(HandshakeState::setup_of(handshake_cipherstate, hash, s, e, self.e_fixed is Some, rs, initiator, self.params, psks@, prologue@, rng) == c);
        }
        HandshakeState::new(
            rng,
            handshake_cipherstate,
            hash,
            s,
            e,
            self.e_fixed.is_some(),
            rs,
            re,
            initiator,
            self.params,
            &psks,
            prologue,
            cipherstates,
            Tracked(j),
        )
    }
}

} // verus!
