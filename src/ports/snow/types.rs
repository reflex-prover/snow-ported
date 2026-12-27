//! snow/src/types.rs: the traits for cryptographic implementations that can be used by Noise. Their contracts are the host
//! contract (docs/ghost-log/snow/host-contract.md): each object computes the functions it names, whatever they are.
use vstd::prelude::*;
use vstd::resource::Loc;
use super::constants::{CIPHERKEYLEN, MAXBLOCKLEN, MAXDHLEN, MAXHASHLEN, TAGLEN};
use super::error::Error;
use super::utils::rest_kept;
use crate::protocol::Noise::crypto::{self, as_key, keylen, maxnonce, padded, taglen, xored, zeros, Bytes, CipherFns, DhFns, HashFns, Pair, Suite};
use crate::protocol::Noise::ledger::{Deed, Ledger, Source, Use};

verus! {

/// What the functions behind the traits are taken to satisfy: the lengths of section 4, within the sizes of snow's buffers.
pub open spec fn dh_ok(x: DhFns) -> bool {
    &&& x.publen <= MAXDHLEN && x.dhlen <= MAXDHLEN
    &&& forall|k: Bytes| (#[trigger] (x.public)(k)).len() == x.publen
    &&& forall|k: Bytes, p: Bytes| #[trigger] (x.dh)(k, p) is Some ==> (x.dh)(k, p).unwrap().len() == x.dhlen
}

pub open spec fn cipher_ok(x: CipherFns) -> bool {
    &&& forall|k: Bytes, n: nat, ad: Bytes, p: Bytes| (#[trigger] (x.encrypt)(k, n, ad, p)).len() == p.len() + taglen()
    &&& forall|k: Bytes, n: nat, ad: Bytes, t: Bytes| #[trigger] (x.decrypt)(k, n, ad, t) is Some ==> t.len() == (x.decrypt)(k, n, ad, t).unwrap().len() + taglen()
}

pub open spec fn hash_ok(x: HashFns) -> bool {
    &&& CIPHERKEYLEN <= x.hashlen <= MAXHASHLEN && MAXHASHLEN <= x.blocklen <= MAXBLOCKLEN
    &&& forall|d: Bytes| (#[trigger] (x.hash)(d)).len() == x.hashlen
}

pub open spec fn suite_ok(x: Suite) -> bool { dh_ok(x.dh) && cipher_ok(x.cipher) && hash_ok(x.hash) }

/// What a hash object may still have when it gave the hash of `input`: that, or nothing.
pub open spec fn spent(data: Bytes, input: Bytes) -> bool { data.len() == 0 || data == input }

/// The input of the second of the two hashes that HMAC is made of.
pub open spec fn hmac_input(h: HashFns, key: Bytes, data: Bytes) -> Bytes {
    let k = padded(key, h.blocklen);
    xored(k, 0x5c) + (h.hash)(xored(k, 0x36) + data)
}

/// The same for the last HMAC of an HKDF with two or three outputs.
pub open spec fn hkdf_input(h: HashFns, chaining_key: Bytes, ikm: Bytes, outputs: int) -> Bytes {
    let temp = crypto::hmac(h, chaining_key, ikm);
    let (one, two, _) = crypto::hkdf(h, chaining_key, ikm);
    if outputs == 2 { hmac_input(h, temp, one + seq![2u8]) } else { hmac_input(h, temp, two + seq![3u8]) }
}

/// CSPRNG operations
pub trait Random: Send + Sync {
    /// Which generator it is.
    spec fn source(&self) -> Source;

    /// The ledger in which each use of it is written.
    spec fn ledger(&self) -> Loc;

    /// Fill `dest` entirely with random data.
    ///
    /// # Errors
    /// Returns `Error::Rng` in the event that the provided RNG failed.
    fn try_fill_bytes(&mut self, dest: &mut [u8], Tracked(ledger): Tracked<&mut Ledger>) -> (r: Result<(), Error>)
        requires old(ledger).id() == old(self).ledger(),
        ensures
            self.source() == old(self).source(), self.ledger() == old(self).ledger(),
            dest@.len() == old(dest)@.len(), r matches Err(e) ==> e is Rng,
            ledger.id() == old(ledger).id(), ledger@ == old(ledger)@.push(Deed::Fill { by: self.source(), octets: if r is Ok { Some(dest@) } else { None } }),
    ;
}

/// Diffie-Hellman operations
pub trait Dh: Send + Sync {
    /// The functions this object computes.
    spec fn fns(&self) -> DhFns;

    /// Which implementation it is.
    spec fn source(&self) -> Source;

    /// The key pair it holds.
    spec fn pair(&self) -> Pair;

    /// The string that the Noise spec defines for the primitive
    fn name(&self) -> &'static str;

    /// The length in bytes of a public key for this primitive
    fn pub_len(&self) -> (r: usize)
        ensures r == self.fns().publen,
    ;

    /// The length in bytes of a private key for this primitive
    fn priv_len(&self) -> (r: usize)
        ensures r == self.fns().privlen,
    ;

    /// Set the private key
    fn set(&mut self, privkey: &[u8])
        requires privkey@.len() == old(self).fns().privlen,
        ensures self.fns() == old(self).fns(), self.pair() == (Pair { private: privkey@, public: (self.fns().public)(privkey@) }),
    ;

    /// Generate a new private key
    ///
    /// # Errors
    /// Returns `Error::Rng` in the event that the provided RNG failed.
    fn generate(&mut self, rng: &mut dyn Random, Tracked(ledger): Tracked<&mut Ledger>) -> (r: Result<(), Error>)
        requires old(ledger).id() == old(rng).ledger(),
        ensures
            self.fns() == old(self).fns(), rng.source() == old(rng).source(), rng.ledger() == old(rng).ledger(),
            r is Ok ==> self.pair().public == (self.fns().public)(self.pair().private),
            r matches Err(e) ==> e is Rng && self.pair() == old(self).pair(),
            // the generator is asked once, and the private key is what it gave
            ledger.id() == old(ledger).id(),
            ledger@ == old(ledger)@.push(Deed::Fill { by: rng.source(), octets: if r is Ok { Some(self.pair().private) } else { None } }),
    ;

    /// Get the public key
    fn pubkey(&self) -> (r: &[u8])
        ensures r@ == self.pair().public,
    ;

    /// Get the private key
    fn privkey(&self) -> (r: &[u8])
        ensures r@ == self.pair().private,
    ;

    /// Calculate a Diffie-Hellman exchange.
    ///
    /// # Errors
    /// Returns `Error::Dh` in the event that the Diffie-Hellman failed.
    fn dh(&self, pubkey: &[u8], out: &mut [u8]) -> (r: Result<(), Error>)
        requires pubkey@.len() >= self.fns().publen, old(out)@.len() >= self.fns().dhlen,
        ensures
            out@.len() == old(out)@.len(),
            ({
                let output = (self.fns().dh)(self.pair().private, pubkey@.take(self.fns().publen as int));
                match r { Ok(_) => output == Some(out@.take(self.fns().dhlen as int)), Err(e) => e is Dh && output is None }
            }),
    ;

    /// The lenght in bytes of of the DH key exchange.
    fn dh_len(&self) -> (r: usize) // [port, T4] no default
        ensures r == self.fns().dhlen,
    ;
}

/// Cipher operations
pub trait Cipher: Send + Sync {
    /// The functions this object computes.
    spec fn fns(&self) -> CipherFns;

    /// Which implementation it is.
    spec fn source(&self) -> Source;

    /// The ledger in which each encryption is written.
    spec fn ledger(&self) -> Loc;

    /// The key it holds.
    spec fn key(&self) -> Bytes;

    /// Its name.
    spec fn called(&self) -> Seq<char>;

    /// The string that the Noise spec defines for the primitive
    fn name(&self) -> (r: &'static str)
        ensures r@ == self.called(),
    ;

    /// Set the key
    fn set(&mut self, key: &[u8; CIPHERKEYLEN])
        ensures self.fns() == old(self).fns(), self.ledger() == old(self).ledger(), self.key() == key@,
    ;

    /// Encrypt (with associated data) a given plaintext.
    fn encrypt(&self, nonce: u64, authtext: &[u8], plaintext: &[u8], out: &mut [u8], Tracked(ledger): Tracked<&mut Ledger>) -> (r: usize)
        requires old(ledger).id() == self.ledger(), old(out)@.len() >= plaintext@.len() + TAGLEN,
        ensures
            rest_kept(out@, old(out)@, r as int), r == plaintext@.len() + TAGLEN,
            out@.take(r as int) == (self.fns().encrypt)(self.key(), nonce as nat, authtext@, plaintext@),
            ledger.id() == old(ledger).id(),
            ledger@ == old(ledger)@.push(Deed::Encrypt(Use { key: self.key(), nonce: nonce as nat, ad: authtext@, plain: plaintext@ })),
    ;

    /// Decrypt (with associated data) a given ciphertext.
    ///
    /// # Errors
    /// Returns `Error::Decrypt` in the event that the decryption failed.
    fn decrypt(&self, nonce: u64, authtext: &[u8], ciphertext: &[u8], out: &mut [u8]) -> (r: Result<usize, Error>)
        requires ciphertext@.len() >= TAGLEN, old(out)@.len() >= ciphertext@.len() - TAGLEN,
        ensures
            // the tag may be left behind the plaintext, and something in the place of a plaintext that is refused; but it is always the same
            rest_kept(out@, old(out)@, ciphertext@.len() as int),
            out@ == (self.fns().left)(self.key(), nonce as nat, authtext@, ciphertext@, old(out)@),
            ({
                let plain = (self.fns().decrypt)(self.key(), nonce as nat, authtext@, ciphertext@);
                match r { Ok(n) => n == ciphertext@.len() - TAGLEN && plain == Some(out@.take(n as int)), Err(e) => e is Decrypt && plain is None }
            }),
    ;

    /// Rekey according to Section 4.2 of the Noise Specification, with a default
    /// implementation guaranteed to be secure for all ciphers.
    fn rekey(&mut self, Tracked(ledger): Tracked<&mut Ledger>)
        requires old(ledger).id() == old(self).ledger(),
        ensures
            self.fns() == old(self).fns(), self.ledger() == old(self).ledger(), self.key() == crypto::rekey(self.fns(), old(self).key()),
            ledger.id() == old(ledger).id(),
            ledger@ == old(ledger)@.push(Deed::Encrypt(Use { key: old(self).key(), nonce: maxnonce(), ad: Seq::empty(), plain: zeros(keylen()) })),
    {
        let mut ciphertext = [0; CIPHERKEYLEN + TAGLEN];
        let ciphertext_len = self.encrypt(u64::MAX, &[], &[0; CIPHERKEYLEN], &mut ciphertext, Tracked(ledger));
        assert(ciphertext_len == ciphertext@.len()); // [port, T4] assert_eq!

        // TODO(mcginty): use `split_array_ref` once stable to avoid memory inefficiency
        let mut key = [0_u8; CIPHERKEYLEN];
        key.copy_from_slice(&ciphertext[..CIPHERKEYLEN]);
        proof {
            let x = ledger@.last()->Encrypt_0;
            assert(x.ad =~= Seq::empty() && x.plain =~= zeros(keylen()));
            let sealed = (self.fns().encrypt)(self.key(), maxnonce(), Seq::empty(), zeros(keylen()));
            assert(ciphertext@.take(48) =~= ciphertext@);
            assert(key@ =~= as_key(sealed));
        }

        self.set(&key);
    }
}

/// Hashing operations
pub trait Hash: Send + Sync {
    /// The function this object computes.
    spec fn fns(&self) -> HashFns;

    /// Which implementation it is.
    spec fn source(&self) -> Source;

    /// The input since the last reset.
    spec fn data(&self) -> Bytes;

    /// The string that the Noise spec defines for the primitive
    fn name(&self) -> &'static str;

    /// The block length for the primitive
    fn block_len(&self) -> (r: usize)
        ensures r == self.fns().blocklen,
    ;

    /// The final hash digest length for the primitive
    fn hash_len(&self) -> (r: usize)
        ensures r == self.fns().hashlen,
    ;

    /// Reset the internal state
    fn reset(&mut self)
        ensures self.fns() == old(self).fns(), self.data() == Seq::<u8>::empty(),
    ;

    /// Provide input to the internal state
    fn input(&mut self, data: &[u8])
        ensures self.fns() == old(self).fns(), self.data() == old(self).data() + data@,
    ;

    /// Get the resulting hash
    fn result(&mut self, out: &mut [u8])
        requires old(out)@.len() >= old(self).fns().hashlen,
        ensures
            self.fns() == old(self).fns(), out@ == (self.fns().hash)(old(self).data()) + old(out)@.skip(self.fns().hashlen as int),
            spent(self.data(), old(self).data()),
    ;

    /// Calculate HMAC, as specified in the Noise spec.
    ///
    /// NOTE: This method clobbers the existing internal state
    fn hmac(&mut self, key: &[u8], data: &[u8], out: &mut [u8])
        requires hash_ok(old(self).fns()), key@.len() <= old(self).fns().blocklen, old(out)@.len() >= old(self).fns().hashlen,
        ensures
            self.fns() == old(self).fns(), out@ == crypto::hmac(self.fns(), key@, data@) + old(out)@.skip(self.fns().hashlen as int),
            spent(self.data(), hmac_input(self.fns(), key@, data@)),
    {
        assert(key.len() <= self.fns().blocklen); // [port, T4] assert!
        let block_len = self.block_len();
        let hash_len = self.hash_len();
        let mut ipad = [0x36_u8; MAXBLOCKLEN];
        let mut opad = [0x5c_u8; MAXBLOCKLEN];
        proof {
            vstd::array::axiom_spec_array_fill_for_copy_type::<u8, MAXBLOCKLEN>(0x36u8);
            vstd::array::axiom_spec_array_fill_for_copy_type::<u8, MAXBLOCKLEN>(0x5cu8);
        }
        for count in 0..key.len()
            invariant
                key@.len() <= MAXBLOCKLEN, ipad@.len() == MAXBLOCKLEN, opad@.len() == MAXBLOCKLEN,
                forall|i: int| 0 <= i < MAXBLOCKLEN ==> #[trigger] ipad@[i] == if i < count { 0x36u8 ^ key@[i] } else { 0x36u8 },
                forall|i: int| 0 <= i < MAXBLOCKLEN ==> #[trigger] opad@[i] == if i < count { 0x5cu8 ^ key@[i] } else { 0x5cu8 },
        {
            ipad[count] = ipad[count] ^ key[count]; // [port, T4]
            opad[count] = opad[count] ^ key[count]; // [port, T4]
        }
        proof {
            let k = padded(key@, block_len as nat);
            assert forall|i: int| 0 <= i < block_len implies #[trigger] ipad@[i] == k[i] ^ 0x36u8 && opad@[i] == k[i] ^ 0x5cu8 by {
                let x = if i < key@.len() { key@[i] } else { 0u8 };
                assert(k[i] == x);
                assert(0x36u8 ^ x == x ^ 0x36u8 && 0x5cu8 ^ x == x ^ 0x5cu8 && 0u8 ^ 0x36u8 == 0x36u8 && 0u8 ^ 0x5cu8 == 0x5cu8) by (bit_vector);
            }
            assert(ipad@.take(block_len as int) =~= xored(k, 0x36));
            assert(opad@.take(block_len as int) =~= xored(k, 0x5c)) by {
                assert forall|i: int| 0 <= i < block_len implies #[trigger] opad@.take(block_len as int)[i] == xored(k, 0x5c)[i] by { assert(ipad@[i] == k[i] ^ 0x36u8); }
            }
        }
        self.reset();
        self.input(&ipad[..block_len]);
        self.input(data);
        let mut inner_output = [0_u8; MAXHASHLEN];
        proof { assert(self.data() =~= ipad@.take(block_len as int) + data@); }
        self.result(&mut inner_output);
        self.reset();
        self.input(&opad[..block_len]);
        self.input(&inner_output[..hash_len]);
        proof { assert(self.data() =~= opad@.take(block_len as int) + inner_output@.take(hash_len as int)); }
        proof { assert(inner_output@.take(hash_len as int) =~= (self.fns().hash)(ipad@.take(block_len as int) + data@)); }
        proof { assert(self.data() == hmac_input(self.fns(), key@, data@)); }
        self.result(out);
    }

    /// Derive keys as specified in the Noise spec.
    ///
    /// NOTE: This method clobbers the existing internal state
    fn hkdf(
        &mut self,
        chaining_key: &[u8],
        input_key_material: &[u8],
        outputs: usize,
        out1: &mut [u8],
        out2: &mut [u8],
        out3: &mut [u8],
    )
        requires
            hash_ok(old(self).fns()), chaining_key@.len() <= old(self).fns().blocklen, outputs == 2 || outputs == 3,
            old(out1)@.len() >= old(self).fns().hashlen, old(out2)@.len() >= old(self).fns().hashlen,
            outputs == 3 ==> old(out3)@.len() >= old(self).fns().hashlen,
        ensures
            self.fns() == old(self).fns(),
            ({
                let out = crypto::hkdf(self.fns(), chaining_key@, input_key_material@);
                let n = self.fns().hashlen as int;
                &&& out1@ == out.0 + old(out1)@.skip(n)
                &&& out2@ == out.1 + old(out2)@.skip(n)
                &&& outputs == 3 ==> out3@ == out.2 + old(out3)@.skip(n)
            }),
            spent(self.data(), hkdf_input(self.fns(), chaining_key@, input_key_material@, outputs as int)),
    {
        let hash_len = self.hash_len();
        let mut temp_key = [0_u8; MAXHASHLEN];
        self.hmac(chaining_key, input_key_material, &mut temp_key);
        proof {
            // the key is given with the zeros that follow it, which HMAC appends anyway
            let temp = crypto::hmac(self.fns(), chaining_key@, input_key_material@);
            assert(padded(temp_key@, self.fns().blocklen) =~= padded(temp, self.fns().blocklen));
            assert forall|d: Bytes| #[trigger] crypto::hmac(self.fns(), temp_key@, d) == crypto::hmac(self.fns(), temp, d) by {}
            assert forall|d: Bytes| #[trigger] hmac_input(self.fns(), temp_key@, d) == hmac_input(self.fns(), temp, d) by {}
            assert forall|d: Bytes| d.len() == 1 && d[0] == 1u8 implies #[trigger] crypto::hmac(self.fns(), temp_key@, d) == crypto::hmac(self.fns(), temp, seq![1u8]) by { assert(d =~= seq![1u8]); }
        }
        self.hmac(&temp_key, &[1_u8], out1);
        if outputs == 1 {
            return;
        }

        let mut in2 = [0_u8; MAXHASHLEN + 1];
        in2[..hash_len].copy_from_slice(&out1[0..hash_len]); // [port, T3]
        in2[hash_len] = 2;
        proof { assert(in2@.take(hash_len + 1) =~= out1@.take(hash_len as int) + seq![2u8]); }
        proof { assert(out1@.take(hash_len as int) =~= crypto::hkdf(self.fns(), chaining_key@, input_key_material@).0); }
        self.hmac(&temp_key, &in2[..hash_len + 1], out2); // [port, T4] ..=
        if outputs == 2 {
            return;
        }

        let mut in3 = [0_u8; MAXHASHLEN + 1];
        in3[..hash_len].copy_from_slice(&out2[0..hash_len]); // [port, T3]
        in3[hash_len] = 3;
        proof { assert(in3@.take(hash_len + 1) =~= out2@.take(hash_len as int) + seq![3u8]); }
        proof { assert(out2@.take(hash_len as int) =~= crypto::hkdf(self.fns(), chaining_key@, input_key_material@).1); }
        self.hmac(&temp_key, &in3[..hash_len + 1], out3); // [port, T4] ..=
    }
}

} // verus!
