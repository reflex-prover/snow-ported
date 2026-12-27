//! The host's traits, said a second time, and a host that has them. Each trait here is the one of `types.rs` or `resolvers/mod.rs` with
//! its contract written out again; an adapter goes from the one to the other and back, so neither may ask more or promise less. The host
//! at the end computes trivial functions, and shows that the premise of the claim can be met.
use vstd::prelude::*;
use vstd::resource::Loc;
use super::constants::{CIPHERKEYLEN, MAXBLOCKLEN, MAXDHLEN, MAXHASHLEN, TAGLEN};
use super::builder::{setup_for, unfit};
use super::drive::{after, fits, op_at, recorded, runs, told, wished, Choice, Op, Outcome, Reply, Told};
use super::error::Error;
use super::exec_bridge::{safe, theorem_exec_snow};
use super::journal::Journal;
use super::params::patterns::{has_static, sends_static};
use super::params::{BaseChoice, CipherChoice, DHChoice, HandshakeChoice, HandshakeModifierList, HandshakePattern, HashChoice, NoiseParams};
use super::resolvers::{BoxedCryptoResolver, CryptoResolver};
use super::types::{Cipher, Dh, Hash, Random};
use crate::protocol::Noise::crypto::{self, as_key, Bytes, CipherFns, DhFns, HashFns, Pair};
use crate::protocol::Noise::ledger::{Deed, Ledger, Licence, Source, Use};
use crate::protocol::Noise::pattern::{base, Name, Token};
use crate::protocol::Noise::session::*;

verus! {

// ---- the lengths of section 4, with numbers ----

pub open spec fn dh_sized(x: DhFns) -> bool {
    &&& x.publen <= 56 && x.dhlen <= 56
    &&& forall|k: Bytes| (#[trigger] (x.public)(k)).len() == x.publen
    &&& forall|k: Bytes, p: Bytes| #[trigger] (x.dh)(k, p) matches Some(o) ==> o.len() == x.dhlen
}

pub open spec fn cipher_sized(x: CipherFns) -> bool {
    &&& forall|k: Bytes, n: nat, ad: Bytes, p: Bytes| (#[trigger] (x.encrypt)(k, n, ad, p)).len() == p.len() + 16
    &&& forall|k: Bytes, n: nat, ad: Bytes, t: Bytes| #[trigger] (x.decrypt)(k, n, ad, t) matches Some(p) ==> t.len() == p.len() + 16
}

pub open spec fn hash_sized(x: HashFns) -> bool {
    &&& 32 <= x.hashlen <= 64 && 64 <= x.blocklen <= 128
    &&& forall|d: Bytes| (#[trigger] (x.hash)(d)).len() == x.hashlen
}

pub proof fn sizes_fixed(d: DhFns, x: CipherFns, h: HashFns)
    ensures super::types::dh_ok(d) == dh_sized(d), super::types::cipher_ok(x) == cipher_sized(x), super::types::hash_ok(h) == hash_sized(h),
{
}

/// HMAC hashes twice (RFC 2104). This is what it hashes the second time: the key with 0x5c, and the first hash.
pub open spec fn outer_input(h: HashFns, key: Bytes, data: Bytes) -> Bytes {
    let block = key + Seq::new((h.blocklen - key.len()) as nat, |i: int| 0u8);
    Seq::new(block.len(), |i: int| block[i] ^ 0x5c) + (h.hash)(Seq::new(block.len(), |i: int| block[i] ^ 0x36) + data)
}

pub proof fn inputs_fixed(h: HashFns, ck: Bytes, ikm: Bytes, d: Bytes)
    ensures
        super::types::hmac_input(h, ck, ikm) == outer_input(h, ck, ikm), crypto::hmac(h, ck, ikm) == (h.hash)(outer_input(h, ck, ikm)),
        super::types::spent(d, ikm) == (d == ikm || d.len() == 0),
        ({
            let (a, b, _) = crypto::hkdf(h, ck, ikm);
            let temp = crypto::hmac(h, ck, ikm);
            &&& super::types::hkdf_input(h, ck, ikm, 2) == outer_input(h, temp, a + seq![2u8]) && b == (h.hash)(outer_input(h, temp, a + seq![2u8]))
            &&& super::types::hkdf_input(h, ck, ikm, 3) == outer_input(h, temp, b + seq![3u8])
        }),
{
    both_inputs(h, ck, ikm);
    let (a, b, _) = crypto::hkdf(h, ck, ikm);
    let temp = crypto::hmac(h, ck, ikm);
    both_inputs(h, temp, a + seq![2u8]);
    both_inputs(h, temp, b + seq![3u8]);
}

proof fn both_inputs(h: HashFns, k: Bytes, d: Bytes)
    ensures super::types::hmac_input(h, k, d) == outer_input(h, k, d),
{
    let block = k + Seq::new((h.blocklen - k.len()) as nat, |i: int| 0u8);
    assert(crypto::padded(k, h.blocklen) =~= block);
    assert(crypto::xored(block, 0x5c) =~= Seq::new(block.len(), |i: int| block[i] ^ 0x5c));
    assert(crypto::xored(block, 0x36) =~= Seq::new(block.len(), |i: int| block[i] ^ 0x36));
}

// ---- the traits ----

/// The host wrote one thing in the ledger, and it is this.
pub open spec fn wrote(ledger: Ledger, before: Ledger, d: Deed) -> bool { ledger.id() == before.id() && ledger@ == before@.push(d) }

/// The host's objects can be given to another thread: this compiles only while `CryptoResolver` asks for `Send`, as upstream does. The
/// other traits ask for it below, in the host's own.
pub fn sendable<T: Send + ?Sized>(x: Box<T>) -> (r: Box<T>)
    ensures r == x,
{
    x
}

pub fn resolver_sendable(x: BoxedCryptoResolver) -> (r: BoxedCryptoResolver)
    ensures r == x,
{
    sendable(x)
}

pub trait RandomHost: Send + Sync {
    spec fn source(&self) -> Source;

    spec fn ledger(&self) -> Loc;

    /// It stays the generator it is, and what it gives, or that it fails, is in the ledger.
    fn fill(&mut self, dest: &mut [u8], Tracked(ledger): Tracked<&mut Ledger>) -> (r: Result<(), Error>)
        requires old(self).ledger() == old(ledger).id(),
        ensures
            self.source() == old(self).source(), self.ledger() == old(self).ledger(), dest@.len() == old(dest)@.len(),
            match r {
                Ok(_) => wrote(*ledger, *old(ledger), Deed::Fill { by: old(self).source(), octets: Some(dest@) }),
                Err(e) => e == Error::Rng && wrote(*ledger, *old(ledger), Deed::Fill { by: old(self).source(), octets: None }),
            },
    ;
}

pub trait DhHost: Send + Sync {
    spec fn computes(&self) -> DhFns;

    spec fn source(&self) -> Source;

    spec fn holds(&self) -> Pair;

    fn name(&self) -> &'static str;

    fn pub_len(&self) -> (r: usize)
        ensures r == self.computes().publen,
    ;

    fn priv_len(&self) -> (r: usize)
        ensures r == self.computes().privlen,
    ;

    /// The private key is asked to have the length of one.
    fn set(&mut self, privkey: &[u8])
        requires privkey@.len() == old(self).computes().privlen,
        ensures
            self.computes() == old(self).computes(), self.holds().private == privkey@, self.holds().public == (self.computes().public)(privkey@),
    ;

    /// The generator is asked once, and what it gives is the private key; the public key goes with it. After an error, the pair is as it was.
    fn generate(&mut self, rng: &mut dyn Random, Tracked(ledger): Tracked<&mut Ledger>) -> (r: Result<(), Error>)
        requires old(rng).ledger() == old(ledger).id(),
        ensures
            self.computes() == old(self).computes(), rng.source() == old(rng).source(), rng.ledger() == old(rng).ledger(),
            match r {
                Ok(_) => {
                    &&& self.holds().public == (self.computes().public)(self.holds().private)
                    &&& wrote(*ledger, *old(ledger), Deed::Fill { by: old(rng).source(), octets: Some(self.holds().private) })
                },
                Err(e) => e == Error::Rng && self.holds() == old(self).holds() && wrote(*ledger, *old(ledger), Deed::Fill { by: old(rng).source(), octets: None }),
            },
    ;

    fn pubkey(&self) -> (r: &[u8])
        ensures r@ == self.holds().public,
    ;

    fn privkey(&self) -> (r: &[u8])
        ensures r@ == self.holds().private,
    ;

    fn dh(&self, pubkey: &[u8], out: &mut [u8]) -> (r: Result<(), Error>)
        requires self.computes().publen <= pubkey@.len(), self.computes().dhlen <= old(out)@.len(),
        ensures
            out@.len() == old(out)@.len(),
            match (r, (self.computes().dh)(self.holds().private, pubkey@.take(self.computes().publen as int))) {
                (Ok(_), Some(x)) => out@.take(self.computes().dhlen as int) == x,
                (Err(e), None) => e == Error::Dh,
                _ => false,
            },
    ;

    fn dh_len(&self) -> (r: usize)
        ensures r == self.computes().dhlen,
    ;
}

pub trait CipherHost: Send + Sync {
    spec fn computes(&self) -> CipherFns;

    spec fn source(&self) -> Source;

    spec fn ledger(&self) -> Loc;

    spec fn holds(&self) -> Bytes;

    spec fn called(&self) -> Seq<char>;

    fn name(&self) -> (r: &'static str)
        ensures r@ == self.called(),
    ;

    fn set(&mut self, key: &[u8; CIPHERKEYLEN])
        ensures self.computes() == old(self).computes(), self.ledger() == old(self).ledger(), self.holds() == key@,
    ;

    /// The key, the nonce, the additional data and the text are in the ledger.
    fn encrypt(&self, nonce: u64, authtext: &[u8], plaintext: &[u8], out: &mut [u8], Tracked(ledger): Tracked<&mut Ledger>) -> (r: usize)
        requires self.ledger() == old(ledger).id(), plaintext@.len() + 16 <= old(out)@.len(),
        ensures
            out@.len() == old(out)@.len(), r == plaintext@.len() + 16, forall|i: int| r <= i < out@.len() ==> #[trigger] out@[i] == old(out)@[i],
            out@.take(r as int) == (self.computes().encrypt)(self.holds(), nonce as nat, authtext@, plaintext@),
            wrote(*ledger, *old(ledger), Deed::Encrypt(Use { key: self.holds(), nonce: nonce as nat, ad: authtext@, plain: plaintext@ })),
    ;

    fn decrypt(&self, nonce: u64, authtext: &[u8], ciphertext: &[u8], out: &mut [u8]) -> (r: Result<usize, Error>)
        requires 16 <= ciphertext@.len() <= old(out)@.len() + 16,
        ensures
            // it writes over no more than the length of the ciphertext
            out@.len() == old(out)@.len(), forall|i: int| ciphertext@.len() <= i < out@.len() ==> #[trigger] out@[i] == old(out)@[i],
            // and what it writes, also when it refuses, comes from its arguments, its key and what was there
            out@ == (self.computes().left)(self.holds(), nonce as nat, authtext@, ciphertext@, old(out)@),
            match (r, (self.computes().decrypt)(self.holds(), nonce as nat, authtext@, ciphertext@)) {
                (Ok(n), Some(p)) => n == ciphertext@.len() - 16 && out@.take(n as int) == p,
                (Err(e), None) => e == Error::Decrypt,
                _ => false,
            },
    ;

    /// REKEY(k): the first 32 octets of ENCRYPT(k, 2^64 - 1, no data, 32 zeros), an encryption like any other.
    fn rekey(&mut self, Tracked(ledger): Tracked<&mut Ledger>)
        requires old(self).ledger() == old(ledger).id(),
        ensures
            self.computes() == old(self).computes(), self.ledger() == old(self).ledger(),
            wrote(*ledger, *old(ledger), Deed::Encrypt(Use { key: old(self).holds(), nonce: 0xffff_ffff_ffff_ffff, ad: seq![], plain: Seq::new(32, |i: int| 0u8) })),
            self.holds() == (self.computes().encrypt)(old(self).holds(), 0xffff_ffff_ffff_ffff, seq![], Seq::new(32, |i: int| 0u8)).take(32),
    ;
}

pub trait HashHost: Send + Sync {
    spec fn computes(&self) -> HashFns;

    spec fn source(&self) -> Source;

    spec fn data(&self) -> Bytes;

    fn name(&self) -> &'static str;

    fn block_len(&self) -> (r: usize)
        ensures r == self.computes().blocklen,
    ;

    fn hash_len(&self) -> (r: usize)
        ensures r == self.computes().hashlen,
    ;

    fn reset(&mut self)
        ensures self.computes() == old(self).computes(), self.data() == Seq::<u8>::empty(),
    ;

    fn input(&mut self, data: &[u8])
        ensures self.computes() == old(self).computes(), self.data() == old(self).data() + data@,
    ;

    /// What is behind the digest in the buffer stays. The object still has its input, or nothing.
    fn result(&mut self, out: &mut [u8])
        requires old(self).computes().hashlen <= old(out)@.len(),
        ensures
            self.computes() == old(self).computes(),
            out@ == (self.computes().hash)(old(self).data()) + old(out)@.skip(self.computes().hashlen as int),
            self.data() == old(self).data() || self.data().len() == 0,
    ;

    fn hmac(&mut self, key: &[u8], data: &[u8], out: &mut [u8])
        requires hash_sized(old(self).computes()), key@.len() <= old(self).computes().blocklen, old(self).computes().hashlen <= old(out)@.len(),
        ensures
            self.computes() == old(self).computes(), out@ == crypto::hmac(self.computes(), key@, data@) + old(out)@.skip(self.computes().hashlen as int),
            self.data() == outer_input(self.computes(), key@, data@) || self.data().len() == 0,
    ;

    fn hkdf(&mut self, chaining_key: &[u8], input_key_material: &[u8], outputs: usize, out1: &mut [u8], out2: &mut [u8], out3: &mut [u8])
        requires
            hash_sized(old(self).computes()), chaining_key@.len() <= old(self).computes().blocklen, outputs == 2 || outputs == 3,
            old(self).computes().hashlen <= old(out1)@.len(), old(self).computes().hashlen <= old(out2)@.len(),
            outputs == 3 ==> old(self).computes().hashlen <= old(out3)@.len(),
        ensures
            self.computes() == old(self).computes(),
            ({
                let (a, b, c) = crypto::hkdf(self.computes(), chaining_key@, input_key_material@);
                let n = self.computes().hashlen as int;
                out1@ == a + old(out1)@.skip(n) && out2@ == b + old(out2)@.skip(n) && (outputs == 3 ==> out3@ == c + old(out3)@.skip(n))
            }),
            ({
                let (a, b, _) = crypto::hkdf(self.computes(), chaining_key@, input_key_material@);
                let temp = crypto::hmac(self.computes(), chaining_key@, input_key_material@);
                self.data() == outer_input(self.computes(), temp, if outputs == 2 { a + seq![2u8] } else { b + seq![3u8] }) || self.data().len() == 0
            }),
    ;
}

/// It says what it has, and what it gives is that: the implementation it names, which computes the functions it names, and writes in
/// the ledger it names.
pub trait ResolverHost: Send {
    spec fn dhs(&self, choice: DHChoice) -> Option<(DhFns, Source)>;

    spec fn hashes(&self, choice: HashChoice) -> Option<(HashFns, Source)>;

    spec fn ciphers(&self, choice: CipherChoice) -> Option<(CipherFns, Seq<char>, Source)>;

    spec fn random(&self) -> Option<Source>;

    /// These are generators, key pairs and ciphers as it gives them: nothing was done to them since.
    spec fn new_random(&self, x: Box<dyn Random>) -> bool;

    spec fn new_dh(&self, choice: DHChoice, x: Box<dyn Dh>) -> bool;

    spec fn new_cipher(&self, choice: CipherChoice, x: Box<dyn Cipher>) -> bool;

    spec fn ledger(&self) -> Loc;

    fn resolve_rng(&self) -> (r: Option<Box<dyn Random>>)
        ensures match (r, self.random()) { (Some(x), Some(o)) => x.source() == o && x.ledger() == self.ledger() && self.new_random(x), (None, None) => true, _ => false },
    ;

    fn resolve_dh(&self, choice: &DHChoice) -> (r: Option<Box<dyn Dh>>)
        ensures
            match (r, self.dhs(*choice)) {
                (Some(x), Some((f, o))) => x.fns() == f && dh_sized(f) && x.source() == o && self.new_dh(*choice, x),
                (None, None) => true,
                _ => false,
            },
    ;

    fn resolve_hash(&self, choice: &HashChoice) -> (r: Option<Box<dyn Hash>>)
        ensures match (r, self.hashes(*choice)) { (Some(x), Some((f, o))) => x.fns() == f && hash_sized(f) && x.source() == o, (None, None) => true, _ => false },
    ;

    fn resolve_cipher(&self, choice: &CipherChoice) -> (r: Option<Box<dyn Cipher>>)
        ensures
            match (r, self.ciphers(*choice)) {
                (Some(x), Some((f, n, o))) => x.fns() == f && x.called() == n && cipher_sized(f) && x.source() == o && x.ledger() == self.ledger() && self.new_cipher(*choice, x),
                (None, None) => true,
                _ => false,
            },
    ;
}

// ---- a host that has the traits here has those of the port ----

pub struct ToPort<T>(pub T);

impl<T: RandomHost> Random for ToPort<T> {
    open spec fn source(&self) -> Source { self.0.source() }

    open spec fn ledger(&self) -> Loc { self.0.ledger() }

    fn try_fill_bytes(&mut self, dest: &mut [u8], Tracked(ledger): Tracked<&mut Ledger>) -> (r: Result<(), Error>) { self.0.fill(dest, Tracked(ledger)) }
}

impl<T: DhHost> Dh for ToPort<T> {
    open spec fn fns(&self) -> DhFns { self.0.computes() }

    open spec fn source(&self) -> Source { self.0.source() }

    open spec fn pair(&self) -> Pair { self.0.holds() }

    fn name(&self) -> &'static str { self.0.name() }

    fn pub_len(&self) -> (r: usize) { self.0.pub_len() }

    fn priv_len(&self) -> (r: usize) { self.0.priv_len() }

    fn set(&mut self, privkey: &[u8]) { self.0.set(privkey) }

    fn generate(&mut self, rng: &mut dyn Random, Tracked(ledger): Tracked<&mut Ledger>) -> (r: Result<(), Error>) { self.0.generate(rng, Tracked(ledger)) }

    fn pubkey(&self) -> (r: &[u8]) { self.0.pubkey() }

    fn privkey(&self) -> (r: &[u8]) { self.0.privkey() }

    fn dh(&self, pubkey: &[u8], out: &mut [u8]) -> (r: Result<(), Error>) { self.0.dh(pubkey, out) }

    fn dh_len(&self) -> (r: usize) { self.0.dh_len() }
}

impl<T: CipherHost> Cipher for ToPort<T> {
    open spec fn fns(&self) -> CipherFns { self.0.computes() }

    open spec fn source(&self) -> Source { self.0.source() }

    open spec fn ledger(&self) -> Loc { self.0.ledger() }

    open spec fn key(&self) -> Bytes { self.0.holds() }

    open spec fn called(&self) -> Seq<char> { self.0.called() }

    fn name(&self) -> (r: &'static str) { self.0.name() }

    fn set(&mut self, key: &[u8; CIPHERKEYLEN]) { self.0.set(key) }

    fn encrypt(&self, nonce: u64, authtext: &[u8], plaintext: &[u8], out: &mut [u8], Tracked(ledger): Tracked<&mut Ledger>) -> (r: usize) {
        self.0.encrypt(nonce, authtext, plaintext, out, Tracked(ledger))
    }

    fn decrypt(&self, nonce: u64, authtext: &[u8], ciphertext: &[u8], out: &mut [u8]) -> (r: Result<usize, Error>) {
        self.0.decrypt(nonce, authtext, ciphertext, out)
    }

    fn rekey(&mut self, Tracked(ledger): Tracked<&mut Ledger>) {
        proof { assert(crypto::zeros(32) =~= Seq::new(32, |i: int| 0u8)); }
        self.0.rekey(Tracked(ledger))
    }
}

impl<T: HashHost> Hash for ToPort<T> {
    open spec fn fns(&self) -> HashFns { self.0.computes() }

    open spec fn source(&self) -> Source { self.0.source() }

    open spec fn data(&self) -> Bytes { self.0.data() }

    fn name(&self) -> &'static str { self.0.name() }

    fn block_len(&self) -> (r: usize) { self.0.block_len() }

    fn hash_len(&self) -> (r: usize) { self.0.hash_len() }

    fn reset(&mut self) { self.0.reset() }

    fn input(&mut self, data: &[u8]) { self.0.input(data) }

    fn result(&mut self, out: &mut [u8]) { self.0.result(out) }

    fn hmac(&mut self, key: &[u8], data: &[u8], out: &mut [u8]) {
        proof { inputs_fixed(self.0.computes(), key@, data@, self.0.data()); }
        self.0.hmac(key, data, out)
    }

    fn hkdf(&mut self, chaining_key: &[u8], input_key_material: &[u8], outputs: usize, out1: &mut [u8], out2: &mut [u8], out3: &mut [u8]) {
        proof { inputs_fixed(self.0.computes(), chaining_key@, input_key_material@, self.0.data()); }
        self.0.hkdf(chaining_key, input_key_material, outputs, out1, out2, out3)
    }
}

impl<T: ResolverHost> CryptoResolver for ToPort<T> {
    open spec fn dh_fns(&self, choice: DHChoice) -> DhFns { self.0.dhs(choice).unwrap().0 }

    open spec fn hash_fns(&self, choice: HashChoice) -> HashFns { self.0.hashes(choice).unwrap().0 }

    open spec fn cipher_fns(&self, choice: CipherChoice) -> CipherFns { self.0.ciphers(choice).unwrap().0 }

    open spec fn cipher_name(&self, choice: CipherChoice) -> Seq<char> { self.0.ciphers(choice).unwrap().1 }

    open spec fn has_rng(&self) -> bool { self.0.random() is Some }

    open spec fn has_dh(&self, choice: DHChoice) -> bool { self.0.dhs(choice) is Some }

    open spec fn has_hash(&self, choice: HashChoice) -> bool { self.0.hashes(choice) is Some }

    open spec fn has_cipher(&self, choice: CipherChoice) -> bool { self.0.ciphers(choice) is Some }

    open spec fn rng_source(&self) -> Source { self.0.random().unwrap() }

    open spec fn dh_source(&self, choice: DHChoice) -> Source { self.0.dhs(choice).unwrap().1 }

    open spec fn hash_source(&self, choice: HashChoice) -> Source { self.0.hashes(choice).unwrap().1 }

    open spec fn cipher_source(&self, choice: CipherChoice) -> Source { self.0.ciphers(choice).unwrap().2 }

    open spec fn fresh_rng(&self, x: Box<dyn Random>) -> bool { self.0.new_random(x) }

    open spec fn fresh_dh(&self, choice: DHChoice, x: Box<dyn Dh>) -> bool { self.0.new_dh(choice, x) }

    open spec fn fresh_cipher(&self, choice: CipherChoice, x: Box<dyn Cipher>) -> bool { self.0.new_cipher(choice, x) }

    open spec fn ledger(&self) -> Loc { self.0.ledger() }

    open spec fn sound(&self) -> bool { true }

    fn resolve_rng(&self) -> (r: Option<Box<dyn Random>>) { self.0.resolve_rng() }

    fn resolve_dh(&self, choice: &DHChoice) -> (r: Option<Box<dyn Dh>>) { self.0.resolve_dh(choice) }

    fn resolve_hash(&self, choice: &HashChoice) -> (r: Option<Box<dyn Hash>>) { self.0.resolve_hash(choice) }

    fn resolve_cipher(&self, choice: &CipherChoice) -> (r: Option<Box<dyn Cipher>>) { self.0.resolve_cipher(choice) }
}

// ---- and the other way ----

pub struct OfPort<T>(pub T);

impl<T: Random> RandomHost for OfPort<T> {
    open spec fn source(&self) -> Source { self.0.source() }

    open spec fn ledger(&self) -> Loc { self.0.ledger() }

    fn fill(&mut self, dest: &mut [u8], Tracked(ledger): Tracked<&mut Ledger>) -> (r: Result<(), Error>) { self.0.try_fill_bytes(dest, Tracked(ledger)) }
}

impl<T: Dh> DhHost for OfPort<T> {
    open spec fn computes(&self) -> DhFns { self.0.fns() }

    open spec fn source(&self) -> Source { self.0.source() }

    open spec fn holds(&self) -> Pair { self.0.pair() }

    fn name(&self) -> &'static str { self.0.name() }

    fn pub_len(&self) -> (r: usize) { self.0.pub_len() }

    fn priv_len(&self) -> (r: usize) { self.0.priv_len() }

    fn set(&mut self, privkey: &[u8]) { self.0.set(privkey) }

    fn generate(&mut self, rng: &mut dyn Random, Tracked(ledger): Tracked<&mut Ledger>) -> (r: Result<(), Error>) { self.0.generate(rng, Tracked(ledger)) }

    fn pubkey(&self) -> (r: &[u8]) { self.0.pubkey() }

    fn privkey(&self) -> (r: &[u8]) { self.0.privkey() }

    fn dh(&self, pubkey: &[u8], out: &mut [u8]) -> (r: Result<(), Error>) { self.0.dh(pubkey, out) }

    fn dh_len(&self) -> (r: usize) { self.0.dh_len() }
}

impl<T: Cipher> CipherHost for OfPort<T> {
    open spec fn computes(&self) -> CipherFns { self.0.fns() }

    open spec fn source(&self) -> Source { self.0.source() }

    open spec fn ledger(&self) -> Loc { self.0.ledger() }

    open spec fn holds(&self) -> Bytes { self.0.key() }

    open spec fn called(&self) -> Seq<char> { self.0.called() }

    fn name(&self) -> (r: &'static str) { self.0.name() }

    fn set(&mut self, key: &[u8; CIPHERKEYLEN]) { self.0.set(key) }

    fn encrypt(&self, nonce: u64, authtext: &[u8], plaintext: &[u8], out: &mut [u8], Tracked(ledger): Tracked<&mut Ledger>) -> (r: usize) {
        self.0.encrypt(nonce, authtext, plaintext, out, Tracked(ledger))
    }

    fn decrypt(&self, nonce: u64, authtext: &[u8], ciphertext: &[u8], out: &mut [u8]) -> (r: Result<usize, Error>) {
        self.0.decrypt(nonce, authtext, ciphertext, out)
    }

    fn rekey(&mut self, Tracked(ledger): Tracked<&mut Ledger>) {
        proof { assert(crypto::zeros(32) =~= Seq::new(32, |i: int| 0u8)); }
        self.0.rekey(Tracked(ledger))
    }
}

impl<T: Hash> HashHost for OfPort<T> {
    open spec fn computes(&self) -> HashFns { self.0.fns() }

    open spec fn source(&self) -> Source { self.0.source() }

    open spec fn data(&self) -> Bytes { self.0.data() }

    fn name(&self) -> &'static str { self.0.name() }

    fn block_len(&self) -> (r: usize) { self.0.block_len() }

    fn hash_len(&self) -> (r: usize) { self.0.hash_len() }

    fn reset(&mut self) { self.0.reset() }

    fn input(&mut self, data: &[u8]) { self.0.input(data) }

    fn result(&mut self, out: &mut [u8]) { self.0.result(out) }

    fn hmac(&mut self, key: &[u8], data: &[u8], out: &mut [u8]) {
        proof { inputs_fixed(self.0.fns(), key@, data@, self.0.data()); }
        self.0.hmac(key, data, out)
    }

    fn hkdf(&mut self, chaining_key: &[u8], input_key_material: &[u8], outputs: usize, out1: &mut [u8], out2: &mut [u8], out3: &mut [u8]) {
        proof { inputs_fixed(self.0.fns(), chaining_key@, input_key_material@, self.0.data()); }
        self.0.hkdf(chaining_key, input_key_material, outputs, out1, out2, out3)
    }
}

/// Of a resolver that may be unsound, what it gives when it is sound.
pub open spec fn gives(x: BoxedCryptoResolver, d: DHChoice, h: HashChoice, c: CipherChoice)
    -> (Option<Source>, Option<(DhFns, Source)>, Option<(HashFns, Source)>, Option<(CipherFns, Seq<char>, Source)>)
{
    (
        if x.has_rng() { Some(x.rng_source()) } else { None },
        if x.has_dh(d) { Some((x.dh_fns(d), x.dh_source(d))) } else { None },
        if x.has_hash(h) { Some((x.hash_fns(h), x.hash_source(h))) } else { None },
        if x.has_cipher(c) { Some((x.cipher_fns(c), x.cipher_name(c), x.cipher_source(c))) } else { None },
    )
}

pub fn resolver_gives(x: &BoxedCryptoResolver, d: DHChoice, h: HashChoice, c: CipherChoice)
    -> (r: (Option<Box<dyn Random>>, Option<Box<dyn Dh>>, Option<Box<dyn Hash>>, Option<Box<dyn Cipher>>))
    requires x.sound(),
    ensures
        match (r.0, gives(*x, d, h, c).0) { (Some(o), Some(y)) => o.source() == y && o.ledger() == x.ledger() && x.fresh_rng(o), (None, None) => true, _ => false },
        match (r.1, gives(*x, d, h, c).1) { (Some(o), Some((f, y))) => o.fns() == f && dh_sized(f) && o.source() == y && x.fresh_dh(d, o), (None, None) => true, _ => false },
        match (r.2, gives(*x, d, h, c).2) { (Some(o), Some((f, y))) => o.fns() == f && hash_sized(f) && o.source() == y, (None, None) => true, _ => false },
        match (r.3, gives(*x, d, h, c).3) {
            (Some(o), Some((f, n, y))) => o.fns() == f && o.called() == n && cipher_sized(f) && o.source() == y && o.ledger() == x.ledger() && x.fresh_cipher(c, o),
            (None, None) => true,
            _ => false,
        },
{
    (x.resolve_rng(), x.resolve_dh(&d), x.resolve_hash(&h), x.resolve_cipher(&c))
}

// ---- a host ----

/// Every key pair is (k, k); the shared secret is the other party's public key.
pub open spec fn toy_dh() -> DhFns {
    DhFns {
        publen: 32, privlen: 32, dhlen: 32,
        public: |k: Bytes| if k.len() == 32 { k } else { Seq::new(32, |i: int| 0u8) },
        dh: |k: Bytes, p: Bytes| if p.len() == 32 { Some(p) } else { None },
    }
}

/// The text and a tag of zeros, which is checked.
pub open spec fn toy_cipher() -> CipherFns {
    CipherFns {
        encrypt: |k: Bytes, n: nat, ad: Bytes, p: Bytes| p + Seq::new(16, |i: int| 0u8),
        decrypt: |k: Bytes, n: nat, ad: Bytes, t: Bytes| if t.len() >= 16 && t.skip(t.len() - 16) =~= Seq::new(16, |i: int| 0u8) { Some(t.take(t.len() - 16)) } else { None },
        left: |k: Bytes, n: nat, ad: Bytes, t: Bytes, b: Bytes| if t.len() >= 16 && t.skip(t.len() - 16) =~= Seq::new(16, |i: int| 0u8) { t.take(t.len() - 16) + b.skip(t.len() - 16) } else { b },
    }
}

pub open spec fn toy_hash() -> HashFns {
    HashFns { hashlen: 32, blocklen: 64, hash: |d: Bytes| Seq::new(32, |i: int| if i < d.len() { d[i] } else { 0u8 }) }
}

pub struct ToyRandom { pub licence: Tracked<Licence> }

impl RandomHost for ToyRandom {
    open spec fn source(&self) -> Source { 0 }

    open spec fn ledger(&self) -> Loc { self.licence@.ledger() }

    fn fill(&mut self, dest: &mut [u8], Tracked(ledger): Tracked<&mut Ledger>) -> (r: Result<(), Error>) {
        proof { ledger.add(self.licence.borrow(), Deed::Fill { by: 0, octets: Some(dest@) }); }
        Ok(())
    }
}

pub struct ToyDh { pub key: [u8; 32] }

impl Dh for ToyDh {
    open spec fn fns(&self) -> DhFns { toy_dh() }

    open spec fn source(&self) -> Source { 0 }

    open spec fn pair(&self) -> Pair { Pair { private: self.key@, public: self.key@ } }

    fn name(&self) -> &'static str { "toy" }

    fn pub_len(&self) -> (r: usize) { 32 }

    fn priv_len(&self) -> (r: usize) { 32 }

    fn set(&mut self, privkey: &[u8]) { self.key.copy_from_slice(privkey); }

    fn generate(&mut self, rng: &mut dyn Random, Tracked(ledger): Tracked<&mut Ledger>) -> (r: Result<(), Error>) {
        let mut key = [0u8; 32];
        rng.try_fill_bytes(&mut key, Tracked(ledger))?;
        self.key = key;
        Ok(())
    }

    fn pubkey(&self) -> (r: &[u8]) { &self.key }

    fn privkey(&self) -> (r: &[u8]) { &self.key }

    fn dh(&self, pubkey: &[u8], out: &mut [u8]) -> (r: Result<(), Error>) {
        out[..32].copy_from_slice(&pubkey[..32]);
        proof { assert(out@.take(32) =~= pubkey@.take(32)); }
        Ok(())
    }

    fn dh_len(&self) -> (r: usize) { 32 }
}

pub struct ToyCipher { pub key: [u8; 32], pub licence: Tracked<Licence> }

impl Cipher for ToyCipher {
    open spec fn fns(&self) -> CipherFns { toy_cipher() }

    open spec fn source(&self) -> Source { 0 }

    open spec fn ledger(&self) -> Loc { self.licence@.ledger() }

    open spec fn key(&self) -> Bytes { self.key@ }

    open spec fn called(&self) -> Seq<char> { "toy"@ }

    fn name(&self) -> (r: &'static str) { "toy" }

    fn set(&mut self, key: &[u8; CIPHERKEYLEN]) { self.key = *key; }

    fn encrypt(&self, nonce: u64, authtext: &[u8], plaintext: &[u8], out: &mut [u8], Tracked(ledger): Tracked<&mut Ledger>) -> (r: usize) {
        proof { ledger.add(self.licence.borrow(), Deed::Encrypt(Use { key: self.key@, nonce: nonce as nat, ad: authtext@, plain: plaintext@ })); }
        let n = plaintext.len();
        assert(n + 16 <= out.len());
        out[..n].copy_from_slice(plaintext);
        let tag = [0u8; 16];
        out[n..n + 16].copy_from_slice(&tag);
        proof { assert(out@.take(n + 16) =~= plaintext@ + Seq::new(16, |i: int| 0u8)); }
        n + 16
    }

    fn decrypt(&self, nonce: u64, authtext: &[u8], ciphertext: &[u8], out: &mut [u8]) -> (r: Result<usize, Error>) {
        let n = ciphertext.len() - 16;
        let mut i = n;
        while i < ciphertext.len()
            invariant n == ciphertext@.len() - 16, n <= i <= ciphertext@.len(), forall|k: int| n <= k < i ==> #[trigger] ciphertext@[k] == 0u8,
            decreases ciphertext@.len() - i,
        {
            if ciphertext[i] != 0 {
                proof { assert(ciphertext@.skip(n as int)[i - n] != 0u8); }
                return Err(Error::Decrypt);
            }
            i += 1;
        }
        out[..n].copy_from_slice(&ciphertext[..n]);
        proof {
            assert(ciphertext@.skip(n as int) =~= Seq::new(16, |i: int| 0u8));
            assert(out@.take(n as int) =~= ciphertext@.take(n as int));
            assert(out@ =~= ciphertext@.take(n as int) + old(out)@.skip(n as int));
        }
        Ok(n)
    }
}

pub struct ToyHash { pub input: Vec<u8> }

impl Hash for ToyHash {
    open spec fn fns(&self) -> HashFns { toy_hash() }

    open spec fn source(&self) -> Source { 0 }

    open spec fn data(&self) -> Bytes { self.input@ }

    fn name(&self) -> &'static str { "toy" }

    fn block_len(&self) -> (r: usize) { 64 }

    fn hash_len(&self) -> (r: usize) { 32 }

    fn reset(&mut self) { self.input = Vec::new(); }

    fn input(&mut self, data: &[u8]) { self.input.extend_from_slice(data); }

    fn result(&mut self, out: &mut [u8]) {
        let ghost before = out@;
        let mut i = 0;
        while i < 32
            invariant
                i <= 32 <= out@.len(), out@.len() == before.len(),
                forall|k: int| 0 <= k < i ==> #[trigger] out@[k] == if k < self.input@.len() { self.input@[k] } else { 0u8 },
                forall|k: int| i <= k < out@.len() ==> #[trigger] out@[k] == before[k], *self == *old(self),
            decreases 32 - i,
        {
            out[i] = if i < self.input.len() { self.input[i] } else { 0 };
            i += 1;
        }
        proof { assert(out@ =~= (toy_hash().hash)(self.input@) + before.skip(32)); }
    }
}

pub struct ToyResolver { pub licence: Tracked<Licence> }

impl ToyResolver {
    fn licence(&self) -> (r: Tracked<Licence>)
        ensures r@.ledger() == self.licence@.ledger(),
    {
        Tracked(self.licence.borrow().another())
    }
}

impl ResolverHost for ToyResolver {
    open spec fn dhs(&self, choice: DHChoice) -> Option<(DhFns, Source)> { if choice is Curve25519 { Some((toy_dh(), 0)) } else { None } }

    open spec fn hashes(&self, choice: HashChoice) -> Option<(HashFns, Source)> { Some((toy_hash(), 0)) }

    open spec fn ciphers(&self, choice: CipherChoice) -> Option<(CipherFns, Seq<char>, Source)> { Some((toy_cipher(), "toy"@, 0)) }

    open spec fn random(&self) -> Option<Source> { Some(0) }

    open spec fn new_random(&self, x: Box<dyn Random>) -> bool { true }

    /// The key pair of a new object is all zeros, and so is the key of a new cipher.
    open spec fn new_dh(&self, choice: DHChoice, x: Box<dyn Dh>) -> bool { x.pair().private == Seq::new(32, |i: int| 0u8) }

    open spec fn new_cipher(&self, choice: CipherChoice, x: Box<dyn Cipher>) -> bool { x.key() == Seq::new(32, |i: int| 0u8) }

    open spec fn ledger(&self) -> Loc { self.licence@.ledger() }

    fn resolve_rng(&self) -> (r: Option<Box<dyn Random>>) { Some(Box::new(ToPort(ToyRandom { licence: self.licence() }))) }

    fn resolve_dh(&self, choice: &DHChoice) -> (r: Option<Box<dyn Dh>>) {
        let key = [0; 32];
        proof { assert(key@ =~= Seq::new(32, |i: int| 0u8)); }
        match choice { DHChoice::Curve25519 => Some(Box::new(ToyDh { key })), _ => None }
    }

    fn resolve_hash(&self, choice: &HashChoice) -> (r: Option<Box<dyn Hash>>) { Some(Box::new(ToyHash { input: Vec::new() })) }

    fn resolve_cipher(&self, choice: &CipherChoice) -> (r: Option<Box<dyn Cipher>>) {
        let key = [0; 32];
        proof { assert(key@ =~= Seq::new(32, |i: int| 0u8)); }
        Some(Box::new(ToyCipher { key, licence: self.licence() }))
    }
}

/// The claim with this host has no premise left but the length of a slice.
pub fn toy_session<'a>(params: NoiseParams, choices: Vec<Choice<'a>>, initiator: bool, ops: Vec<Op>) -> (r: (Tracked<Journal>, Outcome))
    requires forall|i: int| 0 <= i < ops@.len() ==> fits(#[trigger] ops@[i]),
    ensures r.1 is Ran ==> safe(r.0@),
{
    let tracked (ledger, licence) = Ledger::open();
    let resolver: BoxedCryptoResolver = Box::new(ToPort(ToyResolver { licence: Tracked(licence) }));
    theorem_exec_snow(resolver, params, choices, initiator, ops, Tracked(ledger))
}

/// And it is a session: with NN and no keys, nothing keeps the builder from building it, and the first message is not refused unless
/// the host cannot draw a key pair.
pub fn toy_first_message(name: String) -> (r: (Tracked<Journal>, Outcome))
    ensures
        r.1 is Ran, safe(r.0@), r.0@.setup().pattern == base(Name::NN),
        r.1->told@.len() == 1, r.1->told@[0].reply matches Reply::Refused(e) ==> e == Error::Rng,
{
    let handshake = HandshakeChoice { pattern: HandshakePattern::NN, modifiers: HandshakeModifierList { list: Vec::new() } };
    let params = NoiseParams { name, base: BaseChoice::Noise, handshake, dh: DHChoice::Curve25519, cipher: CipherChoice::ChaChaPoly, hash: HashChoice::SHA256 };
    let tracked (ledger, licence) = Ledger::open();
    let resolver: BoxedCryptoResolver = Box::new(ToPort(ToyResolver { licence: Tracked(licence) }));
    let ops = vec![Op::Write { payload: Vec::new(), room: 100 }];
    let ghost choices = Seq::<Choice<'static>>::empty();
    let ghost all = ops@;
    let none: Vec<Choice<'static>> = Vec::new();
    let (Tracked(j), o) = theorem_exec_snow(resolver, params, none, true, ops, Tracked(ledger));
    proof {
        assert(none@ =~= choices);
        nn_is_built(resolver, params, j, all, o);
    }
    (Tracked(j), o)
}

#[verifier::spinoff_prover]
proof fn nn_is_built(resolver: BoxedCryptoResolver, params: NoiseParams, j: Journal, ops: Seq<Op>, o: Outcome)
    requires
        told(resolver, params, seq![], true, ops, j, o), resolver.has_rng(), resolver.has_dh(params.dh), resolver.dh_fns(params.dh) == toy_dh(),
        resolver.has_hash(params.hash), resolver.has_cipher(params.cipher), params.handshake.pattern is NN, params.handshake.modifiers.list@.len() == 0,
        ops.len() == 1, ops[0] matches Op::Write { payload, room } && payload@.len() == 0 && room == 100,
    ensures o is Ran, j.setup().pattern == base(Name::NN), o->told@.len() == 1, o->told@[0].reply matches Reply::Refused(e) ==> e == Error::Rng,
{
    let w = wished(seq![]).unwrap();
    let c = setup_for(resolver, params, w, true);
    assert(params.handshake.chosen() == Some(base(Name::NN)));
    nn();
    if o is NotBuilt { assert(!unfit(resolver, params, w, true, o->NotBuilt_0)); }
    first_message(c, j, ops, o->told@);
}

proof fn nn()
    ensures ({
        let h = base(Name::NN);
        !has_static(h, true) && h.pre_initiator.len() == 0 && h.pre_responder.len() == 0 && h.messages.len() == 2 && h.messages[0] =~= seq![Token::E] && !h.psk
    }),
{
    let h = base(Name::NN);
    assert forall|i: int| 0 <= i < h.messages.len() implies !sends_static(#[trigger] h.messages[i]) by {}
}

#[verifier::spinoff_prover]
proof fn first_message(c: Setup, j: Journal, ops: Seq<Op>, told: Seq<Told>)
    requires
        c.pattern == base(Name::NN), c.initiator, c.fixed_e is None, c.suite.dh == toy_dh(),
        exists|es: Seq<Event>, cut: Seq<int>| recorded(j, es) && #[trigger] runs(c, es, cut, ops, told, 1),
        j.setup() == c, ops.len() == 1, ops[0] matches Op::Write { payload, room } && payload@.len() == 0 && room == 100,
    ensures told.len() == 1, told[0].reply matches Reply::Refused(e) ==> e == Error::Rng,
{
    hide(base);
    nn();
    let (es, cut) = choose|es: Seq<Event>, cut: Seq<int>| recorded(j, es) && #[trigger] runs(c, es, cut, ops, told, 1);
    assert(op_at(c, es, cut, ops, told, 0));
    let s = started(c);
    let e = es[1];
    assert(es.take(1).drop_last() =~= seq![]);
    assert(es.drop_last() =~= es.take(1));
    assert(es.subrange(1, 2)[0] == e);
    assert(after(c, initial(), es.take(1)) == s);
    assert(can(c, s, e));
    assert(c.pattern.messages[0] =~= seq![Token::E]);
    let ts = present(c, s);
    assert(ts.drop_last() =~= seq![]);
    reveal_with_fuel(write_fault, 2);
    reveal_with_fuel(write_tokens, 2);
    reveal_with_fuel(tokens_size, 2);
}

} // verus!
