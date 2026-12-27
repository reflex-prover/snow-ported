//! snow/src/resolvers/mod.rs: the wrappers around the default collection of cryptography and entropy providers. The default and
//! the ring resolver are the host's (docs/ghost-log/snow/host-contract.md).
use vstd::prelude::*;
use vstd::resource::Loc;
use super::params::{CipherChoice, DHChoice, HashChoice};
use super::types::{cipher_ok, dh_ok, hash_ok, Cipher, Dh, Hash, Random};
use crate::protocol::Noise::crypto::{CipherFns, DhFns, HashFns};
use crate::protocol::Noise::ledger::Source;

verus! {

/// Boxed `CryptoResolver`
pub type BoxedCryptoResolver = Box<dyn CryptoResolver>; // [port, T4] `+ Send`

/// An object that resolves the providers of Noise crypto choices
pub trait CryptoResolver: Send { // [port, T4]
    /// The functions that a choice names, whether or not this object has an implementation.
    spec fn dh_fns(&self, choice: DHChoice) -> DhFns;

    spec fn hash_fns(&self, choice: HashChoice) -> HashFns;

    spec fn cipher_fns(&self, choice: CipherChoice) -> CipherFns;

    spec fn cipher_name(&self, choice: CipherChoice) -> Seq<char>;

    /// What it has an implementation of.
    spec fn has_rng(&self) -> bool;

    spec fn has_dh(&self, choice: DHChoice) -> bool;

    spec fn has_hash(&self, choice: HashChoice) -> bool;

    spec fn has_cipher(&self, choice: CipherChoice) -> bool;

    /// Which implementations it gives, where it has one.
    spec fn rng_source(&self) -> Source;

    spec fn dh_source(&self, choice: DHChoice) -> Source;

    spec fn hash_source(&self, choice: HashChoice) -> Source;

    spec fn cipher_source(&self, choice: CipherChoice) -> Source;

    /// These are objects as it gives them: nothing was done to them since. So a key pair or a key that is in one is not of the session.
    spec fn fresh_rng(&self, x: Box<dyn Random>) -> bool;

    spec fn fresh_dh(&self, choice: DHChoice, x: Box<dyn Dh>) -> bool;

    spec fn fresh_cipher(&self, choice: CipherChoice, x: Box<dyn Cipher>) -> bool;

    /// The ledger of all that it gives.
    spec fn ledger(&self) -> Loc;

    /// What it is made of agrees on these functions, and has one ledger.
    spec fn sound(&self) -> bool;

    /// Provide an implementation of the Random trait or None if none available.
    fn resolve_rng(&self) -> (r: Option<Box<dyn Random>>)
        requires self.sound(),
        ensures r is Some == self.has_rng(), r matches Some(x) ==> x.source() == self.rng_source() && x.ledger() == self.ledger() && self.fresh_rng(x),
    ;

    /// Provide an implementation of the Dh trait for the given `DHChoice` or None if unavailable.
    fn resolve_dh(&self, choice: &DHChoice) -> (r: Option<Box<dyn Dh>>)
        requires self.sound(),
        ensures
            r is Some == self.has_dh(*choice),
            r matches Some(x) ==> x.fns() == self.dh_fns(*choice) && dh_ok(x.fns()) && x.source() == self.dh_source(*choice) && self.fresh_dh(*choice, x),
    ;

    /// Provide an implementation of the Hash trait for the given `HashChoice` or None if unavailable.
    fn resolve_hash(&self, choice: &HashChoice) -> (r: Option<Box<dyn Hash>>)
        requires self.sound(),
        ensures
            r is Some == self.has_hash(*choice),
            r matches Some(x) ==> x.fns() == self.hash_fns(*choice) && hash_ok(x.fns()) && x.source() == self.hash_source(*choice),
    ;

    /// Provide an implementation of the Cipher trait for the given `CipherChoice` or None if unavailable.
    fn resolve_cipher(&self, choice: &CipherChoice) -> (r: Option<Box<dyn Cipher>>)
        requires self.sound(),
        ensures
            r is Some == self.has_cipher(*choice),
            r matches Some(x) ==> {
                &&& x.fns() == self.cipher_fns(*choice) && cipher_ok(x.fns()) && x.called() == self.cipher_name(*choice)
                &&& x.source() == self.cipher_source(*choice) && x.ledger() == self.ledger() && self.fresh_cipher(*choice, x)
            },
    ;
}

/// A helper resolver that can opportunistically use one resolver, but
/// can fallback to another if the first didn't have an implementation for
/// a given primitive.
pub struct FallbackResolver {
    pub preferred: BoxedCryptoResolver, // [port, T5]
    pub fallback: BoxedCryptoResolver, // [port, T5]
}

impl FallbackResolver {
    /// Create a new `FallbackResolver` that holds the primary and secondary resolver.
    pub fn new(preferred: BoxedCryptoResolver, fallback: BoxedCryptoResolver) -> (r: Self)
        ensures r.preferred == preferred, r.fallback == fallback,
    {
        Self { preferred, fallback }
    }
}

impl CryptoResolver for FallbackResolver {
    open spec fn dh_fns(&self, choice: DHChoice) -> DhFns { self.preferred.dh_fns(choice) }

    open spec fn hash_fns(&self, choice: HashChoice) -> HashFns { self.preferred.hash_fns(choice) }

    open spec fn cipher_fns(&self, choice: CipherChoice) -> CipherFns { self.preferred.cipher_fns(choice) }

    open spec fn cipher_name(&self, choice: CipherChoice) -> Seq<char> { self.preferred.cipher_name(choice) }

    open spec fn has_rng(&self) -> bool { self.preferred.has_rng() || self.fallback.has_rng() }

    open spec fn has_dh(&self, choice: DHChoice) -> bool { self.preferred.has_dh(choice) || self.fallback.has_dh(choice) }

    open spec fn has_hash(&self, choice: HashChoice) -> bool { self.preferred.has_hash(choice) || self.fallback.has_hash(choice) }

    open spec fn has_cipher(&self, choice: CipherChoice) -> bool { self.preferred.has_cipher(choice) || self.fallback.has_cipher(choice) }

    // the preferred one wherever there is one
    open spec fn rng_source(&self) -> Source { if self.preferred.has_rng() { self.preferred.rng_source() } else { self.fallback.rng_source() } }

    open spec fn dh_source(&self, choice: DHChoice) -> Source { if self.preferred.has_dh(choice) { self.preferred.dh_source(choice) } else { self.fallback.dh_source(choice) } }

    open spec fn hash_source(&self, choice: HashChoice) -> Source { if self.preferred.has_hash(choice) { self.preferred.hash_source(choice) } else { self.fallback.hash_source(choice) } }

    open spec fn cipher_source(&self, choice: CipherChoice) -> Source {
        if self.preferred.has_cipher(choice) { self.preferred.cipher_source(choice) } else { self.fallback.cipher_source(choice) }
    }

    open spec fn fresh_rng(&self, x: Box<dyn Random>) -> bool { if self.preferred.has_rng() { self.preferred.fresh_rng(x) } else { self.fallback.fresh_rng(x) } }

    open spec fn fresh_dh(&self, choice: DHChoice, x: Box<dyn Dh>) -> bool {
        if self.preferred.has_dh(choice) { self.preferred.fresh_dh(choice, x) } else { self.fallback.fresh_dh(choice, x) }
    }

    open spec fn fresh_cipher(&self, choice: CipherChoice, x: Box<dyn Cipher>) -> bool {
        if self.preferred.has_cipher(choice) { self.preferred.fresh_cipher(choice, x) } else { self.fallback.fresh_cipher(choice, x) }
    }

    open spec fn ledger(&self) -> Loc { self.preferred.ledger() }

    open spec fn sound(&self) -> bool {
        &&& self.preferred.sound() && self.fallback.sound() && self.preferred.ledger() == self.fallback.ledger()
        &&& forall|x: DHChoice| #[trigger] self.preferred.dh_fns(x) == self.fallback.dh_fns(x)
        &&& forall|x: HashChoice| #[trigger] self.preferred.hash_fns(x) == self.fallback.hash_fns(x)
        &&& forall|x: CipherChoice| #[trigger] self.preferred.cipher_fns(x) == self.fallback.cipher_fns(x)
        &&& forall|x: CipherChoice| #[trigger] self.preferred.cipher_name(x) == self.fallback.cipher_name(x)
    }

    fn resolve_rng(&self) -> (r: Option<Box<dyn Random>>) {
        match self.preferred.resolve_rng() { Some(x) => Some(x), None => self.fallback.resolve_rng() } // [port, T4]
    }

    fn resolve_dh(&self, choice: &DHChoice) -> (r: Option<Box<dyn Dh>>) {
        match self.preferred.resolve_dh(choice) { Some(x) => Some(x), None => self.fallback.resolve_dh(choice) } // [port, T4]
    }

    fn resolve_hash(&self, choice: &HashChoice) -> (r: Option<Box<dyn Hash>>) {
        match self.preferred.resolve_hash(choice) { Some(x) => Some(x), None => self.fallback.resolve_hash(choice) } // [port, T4]
    }

    fn resolve_cipher(&self, choice: &CipherChoice) -> (r: Option<Box<dyn Cipher>>) {
        match self.preferred.resolve_cipher(choice) { Some(x) => Some(x), None => self.fallback.resolve_cipher(choice) } // [port, T4]
    }
}

} // verus!
