// snow's cryptography behind the port's traits, and the same with a record of every encryption behind snow's own.
// Specification functions of the port's traits are never called, and the ledger is a ghost: there is nothing of it here.
use snow::types as ut;
use snow_port::ports::snow as port;
use snow_port::protocol::Noise::crypto::{CipherFns, DhFns, HashFns, Pair};
use snow_port::protocol::Noise::ledger::{Ledger, Source};
use std::sync::{Arc, Mutex};
use vstd::prelude::{Seq, Tracked};
use vstd::resource::Loc;

/// One encryption.
#[derive(Clone, PartialEq, Debug)]
pub struct Use { pub key: [u8; 32], pub nonce: u64, pub ad: Vec<u8>, pub plain: Vec<u8> }
pub type Log = Arc<Mutex<Vec<Use>>>;

/// Every call that changes one of the host's objects, and every DECRYPT: which one, and a digest of what it was given.
pub type Work = Arc<Mutex<Vec<(&'static str, u64)>>>;
fn does(work: &Work, what: &'static str, given: &[&[u8]]) {
    let mut h = std::hash::DefaultHasher::new();
    std::hash::Hash::hash(given, &mut h);
    work.lock().unwrap().push((what, std::hash::Hasher::finish(&h)));
}

/// What the two resolvers are made with, so that both sides see the same host.
#[derive(Clone)]
pub struct Host {
    pub seed: u64,
    /// The generator fails now and then.
    pub flaky: bool,
    /// Some public keys are refused by DH(), always the same.
    pub picky: bool,
    /// Without a generator, DH, hash or cipher: bits 1, 2, 4 and 8.
    pub lacks: u8,
    pub ring: bool,
    pub log: Log,
    pub work: Work,
}

pub struct Gen { state: u64, flaky: bool }
impl Gen {
    fn fill(&mut self, dest: &mut [u8]) -> bool {
        for b in dest.iter_mut() {
            self.state = self.state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *b = (self.state >> 56) as u8;
        }
        !(self.flaky && self.state >> 40 & 7 == 0)
    }
}
impl ut::Random for Gen {
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), snow::Error> { if self.fill(dest) { Ok(()) } else { Err(snow::Error::Rng) } }
}
impl port::types::Random for Gen {
    fn source(&self) -> Source { unreachable!() }
    fn ledger(&self) -> Loc { unreachable!() }
    fn try_fill_bytes(&mut self, dest: &mut [u8], _: Tracked<&mut Ledger>) -> Result<(), port::error::Error> { if self.fill(dest) { Ok(()) } else { Err(port::error::Error::Rng) } }
}
struct Back<'a>(&'a mut dyn port::types::Random);
impl ut::Random for Back<'_> {
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), snow::Error> { self.0.try_fill_bytes(dest, Tracked::assume_new()).map_err(|_| snow::Error::Rng) }
}

pub struct D { pub x: Box<dyn ut::Dh>, pub picky: bool, pub work: Work }
impl D {
    fn refuses(&self, k: &[u8]) -> bool { self.picky && k[0] % 16 == 3 }
}
impl ut::Dh for D {
    fn name(&self) -> &'static str { self.x.name() }
    fn pub_len(&self) -> usize { self.x.pub_len() }
    fn priv_len(&self) -> usize { self.x.priv_len() }
    fn set(&mut self, k: &[u8]) { does(&self.work, "set a private key", &[k]); self.x.set(k) }
    fn generate(&mut self, rng: &mut dyn ut::Random) -> Result<(), snow::Error> { does(&self.work, "generate", &[self.x.privkey()]); self.x.generate(rng) }
    fn pubkey(&self) -> &[u8] { self.x.pubkey() }
    fn privkey(&self) -> &[u8] { self.x.privkey() }
    fn dh(&self, k: &[u8], out: &mut [u8]) -> Result<(), snow::Error> { if self.refuses(k) { Err(snow::Error::Dh) } else { self.x.dh(k, out) } }
}
impl port::types::Dh for D {
    fn fns(&self) -> DhFns { unreachable!() }
    fn source(&self) -> Source { unreachable!() }
    fn pair(&self) -> Pair { unreachable!() }
    fn name(&self) -> &'static str { self.x.name() }
    fn pub_len(&self) -> usize { self.x.pub_len() }
    fn priv_len(&self) -> usize { self.x.priv_len() }
    fn set(&mut self, k: &[u8]) { does(&self.work, "set a private key", &[k]); self.x.set(k) }
    fn generate(&mut self, rng: &mut dyn port::types::Random, _: Tracked<&mut Ledger>) -> Result<(), port::error::Error> {
        does(&self.work, "generate", &[self.x.privkey()]);
        self.x.generate(&mut Back(rng)).map_err(|_| port::error::Error::Rng)
    }
    fn pubkey(&self) -> &[u8] { self.x.pubkey() }
    fn privkey(&self) -> &[u8] { self.x.privkey() }
    fn dh(&self, k: &[u8], out: &mut [u8]) -> Result<(), port::error::Error> {
        if self.refuses(k) { Err(port::error::Error::Dh) } else { self.x.dh(k, out).map_err(|_| port::error::Error::Dh) }
    }
    fn dh_len(&self) -> usize { self.x.dh_len() }
}

/// `rekey` is not passed on: both traits' own is made of `encrypt` and `set`, so its encryption is in the record too.
pub struct C { pub x: Box<dyn ut::Cipher>, pub key: [u8; 32], pub log: Log, pub work: Work }
impl C {
    fn note(&self, nonce: u64, ad: &[u8], plain: &[u8]) { self.log.lock().unwrap().push(Use { key: self.key, nonce, ad: ad.to_vec(), plain: plain.to_vec() }); }
    fn install(&mut self, k: &[u8; 32]) {
        does(&self.work, "set a cipher key", &[k]);
        self.key = *k;
        self.x.set(k)
    }
    fn open(&self, n: u64, ad: &[u8], c: &[u8], out: &mut [u8]) -> Result<usize, snow::Error> {
        does(&self.work, "decrypt", &[&self.key, &n.to_le_bytes(), ad, c, out]);
        self.x.decrypt(n, ad, c, out)
    }
}
impl ut::Cipher for C {
    fn name(&self) -> &'static str { self.x.name() }
    fn set(&mut self, k: &[u8; 32]) { self.install(k) }
    fn encrypt(&self, n: u64, ad: &[u8], p: &[u8], out: &mut [u8]) -> usize { self.note(n, ad, p); self.x.encrypt(n, ad, p, out) }
    fn decrypt(&self, n: u64, ad: &[u8], c: &[u8], out: &mut [u8]) -> Result<usize, snow::Error> { self.open(n, ad, c, out) }
}
impl port::types::Cipher for C {
    fn fns(&self) -> CipherFns { unreachable!() }
    fn source(&self) -> Source { unreachable!() }
    fn ledger(&self) -> Loc { unreachable!() }
    fn key(&self) -> Seq<u8> { unreachable!() }
    fn called(&self) -> Seq<char> { unreachable!() }
    fn name(&self) -> &'static str { self.x.name() }
    fn set(&mut self, k: &[u8; 32]) { self.install(k) }
    fn encrypt(&self, n: u64, ad: &[u8], p: &[u8], out: &mut [u8], _: Tracked<&mut Ledger>) -> usize { self.note(n, ad, p); self.x.encrypt(n, ad, p, out) }
    fn decrypt(&self, n: u64, ad: &[u8], c: &[u8], out: &mut [u8]) -> Result<usize, port::error::Error> {
        self.open(n, ad, c, out).map_err(|_| port::error::Error::Decrypt)
    }
}

/// `hmac` and `hkdf` are each trait's own, made of the three functions here: no resolver of snow has others.
pub struct H(pub Box<dyn ut::Hash>, pub Work);
impl H {
    fn note(&self, what: &'static str, d: &[u8]) { does(&self.1, what, &[d]); }
}
impl ut::Hash for H {
    fn name(&self) -> &'static str { self.0.name() }
    fn block_len(&self) -> usize { self.0.block_len() }
    fn hash_len(&self) -> usize { self.0.hash_len() }
    fn reset(&mut self) { self.note("reset", &[]); self.0.reset() }
    fn input(&mut self, d: &[u8]) { self.note("input", d); self.0.input(d) }
    fn result(&mut self, out: &mut [u8]) { self.note("result", &[]); self.0.result(out) }
}
impl port::types::Hash for H {
    fn fns(&self) -> HashFns { unreachable!() }
    fn source(&self) -> Source { unreachable!() }
    fn data(&self) -> Seq<u8> { unreachable!() }
    fn name(&self) -> &'static str { self.0.name() }
    fn block_len(&self) -> usize { self.0.block_len() }
    fn hash_len(&self) -> usize { self.0.hash_len() }
    fn reset(&mut self) { self.note("reset", &[]); self.0.reset() }
    fn input(&mut self, d: &[u8]) { self.note("input", d); self.0.input(d) }
    fn result(&mut self, out: &mut [u8]) { self.note("result", &[]); self.0.result(out) }
}

impl Host {
    fn base(&self) -> Box<dyn snow::resolvers::CryptoResolver> {
        if self.ring {
            Box::new(snow::resolvers::FallbackResolver::new(Box::new(snow::resolvers::RingResolver), Box::new(snow::resolvers::DefaultResolver)))
        } else {
            Box::new(snow::resolvers::DefaultResolver)
        }
    }
    fn generator(&self) -> Option<Gen> { (self.lacks & 1 == 0).then(|| Gen { state: self.seed, flaky: self.flaky }) }
    fn dh(&self, c: &snow::params::DHChoice) -> Option<D> { if self.lacks & 2 != 0 { None } else { self.base().resolve_dh(c).map(|x| D { x, picky: self.picky, work: self.work.clone() }) } }
    fn hash(&self, c: &snow::params::HashChoice) -> Option<H> { if self.lacks & 4 != 0 { None } else { self.base().resolve_hash(c).map(|x| H(x, self.work.clone())) } }
    fn cipher(&self, c: &snow::params::CipherChoice) -> Option<C> {
        if self.lacks & 8 != 0 { None } else { self.base().resolve_cipher(c).map(|x| C { x, key: [0; 32], log: self.log.clone(), work: self.work.clone() }) }
    }
}
impl snow::resolvers::CryptoResolver for Host {
    fn resolve_rng(&self) -> Option<Box<dyn ut::Random>> { self.generator().map(|x| Box::new(x) as _) }
    fn resolve_dh(&self, c: &snow::params::DHChoice) -> Option<Box<dyn ut::Dh>> { self.dh(c).map(|x| Box::new(x) as _) }
    fn resolve_hash(&self, c: &snow::params::HashChoice) -> Option<Box<dyn ut::Hash>> { self.hash(c).map(|x| Box::new(x) as _) }
    fn resolve_cipher(&self, c: &snow::params::CipherChoice) -> Option<Box<dyn ut::Cipher>> { self.cipher(c).map(|x| Box::new(x) as _) }
}
impl port::resolvers::CryptoResolver for Host {
    fn dh_fns(&self, _: port::params::DHChoice) -> DhFns { unreachable!() }
    fn hash_fns(&self, _: port::params::HashChoice) -> HashFns { unreachable!() }
    fn cipher_fns(&self, _: port::params::CipherChoice) -> CipherFns { unreachable!() }
    fn cipher_name(&self, _: port::params::CipherChoice) -> Seq<char> { unreachable!() }
    fn has_rng(&self) -> bool { unreachable!() }
    fn has_dh(&self, _: port::params::DHChoice) -> bool { unreachable!() }
    fn has_hash(&self, _: port::params::HashChoice) -> bool { unreachable!() }
    fn has_cipher(&self, _: port::params::CipherChoice) -> bool { unreachable!() }
    fn rng_source(&self) -> Source { unreachable!() }
    fn dh_source(&self, _: port::params::DHChoice) -> Source { unreachable!() }
    fn hash_source(&self, _: port::params::HashChoice) -> Source { unreachable!() }
    fn cipher_source(&self, _: port::params::CipherChoice) -> Source { unreachable!() }
    fn fresh_rng(&self, _: Box<dyn port::types::Random>) -> bool { unreachable!() }
    fn fresh_dh(&self, _: port::params::DHChoice, _: Box<dyn port::types::Dh>) -> bool { unreachable!() }
    fn fresh_cipher(&self, _: port::params::CipherChoice, _: Box<dyn port::types::Cipher>) -> bool { unreachable!() }
    fn ledger(&self) -> Loc { unreachable!() }
    fn sound(&self) -> bool { unreachable!() }

    fn resolve_rng(&self) -> Option<Box<dyn port::types::Random>> { self.generator().map(|x| Box::new(x) as _) }
    fn resolve_dh(&self, c: &port::params::DHChoice) -> Option<Box<dyn port::types::Dh>> {
        let c = match c { port::params::DHChoice::Curve25519 => snow::params::DHChoice::Curve25519, port::params::DHChoice::Curve448 => snow::params::DHChoice::Curve448 };
        self.dh(&c).map(|x| Box::new(x) as _)
    }
    fn resolve_hash(&self, c: &port::params::HashChoice) -> Option<Box<dyn port::types::Hash>> {
        use port::params::HashChoice as P;
        use snow::params::HashChoice as U;
        let c = match c { P::SHA256 => U::SHA256, P::SHA512 => U::SHA512, P::Blake2s => U::Blake2s, P::Blake2b => U::Blake2b, P::Blake3 => U::Blake3 };
        self.hash(&c).map(|x| Box::new(x) as _)
    }
    fn resolve_cipher(&self, c: &port::params::CipherChoice) -> Option<Box<dyn port::types::Cipher>> {
        use port::params::CipherChoice as P;
        use snow::params::CipherChoice as U;
        let c = match c { P::ChaChaPoly => U::ChaChaPoly, P::XChaChaPoly => U::XChaChaPoly, P::AESGCM => U::AESGCM };
        self.cipher(&c).map(|x| Box::new(x) as _)
    }
}
