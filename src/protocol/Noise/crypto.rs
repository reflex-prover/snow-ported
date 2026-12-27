//! Section 4: the DH, cipher and hash functions a Noise protocol is instantiated with. They are parameters of the model.
use vstd::prelude::*;

verus! {

pub type Bytes = Seq<u8>;

/// A DH key pair (section 4.1).
pub struct Pair {
    pub private: Bytes,
    pub public: Bytes,
}

/// Section 4.1. Noise has one DHLEN for public keys and DH outputs; the two lengths are kept apart here.
pub struct DhFns {
    pub publen: nat,
    pub privlen: nat,
    pub dhlen: nat,
    /// The public key of a private key.
    pub public: spec_fn(Bytes) -> Bytes,
    /// DH(key_pair, public_key), of the private key and the public key. `None`: it signals an error.
    pub dh: spec_fn(Bytes, Bytes) -> Option<Bytes>,
}

/// Section 4.2.
pub struct CipherFns {
    /// ENCRYPT(k, n, ad, plaintext).
    pub encrypt: spec_fn(Bytes, nat, Bytes, Bytes) -> Bytes,
    /// DECRYPT(k, n, ad, ciphertext). `None`: authentication fails.
    pub decrypt: spec_fn(Bytes, nat, Bytes, Bytes) -> Option<Bytes>,
    /// What an implementation of DECRYPT(k, n, ad, ciphertext) leaves in the buffer that it is given for the plaintext, of what was
    /// there: the plaintext, and what it needed the room for. No step of the model reads it.
    pub left: spec_fn(Bytes, nat, Bytes, Bytes, Bytes) -> Bytes,
}

/// Section 4.3.
pub struct HashFns {
    pub hashlen: nat,
    pub blocklen: nat,
    pub hash: spec_fn(Bytes) -> Bytes,
}

pub struct Suite {
    pub dh: DhFns,
    pub cipher: CipherFns,
    pub hash: HashFns,
}

/// The authentication data at the end of a ciphertext, in octets (section 4.2).
pub open spec fn taglen() -> nat { 16 }

/// The size of a cipher key (section 4.2).
pub open spec fn keylen() -> nat { 32 }

/// The size of a pre-shared key (section 9.2).
pub open spec fn psklen() -> nat { 32 }

/// 2^64-1, "reserved for other use" (section 5.1): Rekey() uses it (section 4.2).
pub open spec fn maxnonce() -> nat { 0xffff_ffff_ffff_ffff }

/// "All Noise messages are less than or equal to 65535 bytes in length" (section 3).
pub open spec fn maxmsglen() -> nat { 65535 }

pub open spec fn zeros(n: nat) -> Bytes { Seq::new(n, |i: int| 0u8) }

/// `b` with zero octets appended to make `n`.
pub open spec fn padded(b: Bytes, n: nat) -> Bytes { b + zeros((n - b.len()) as nat) }

pub open spec fn xored(b: Bytes, x: u8) -> Bytes { Seq::new(b.len(), |i: int| b[i] ^ x) }

/// HMAC (RFC 2104) with a key of at most BLOCKLEN octets.
pub open spec fn hmac(h: HashFns, key: Bytes, data: Bytes) -> Bytes {
    let k = padded(key, h.blocklen);
    (h.hash)(xored(k, 0x5c) + (h.hash)(xored(k, 0x36) + data))
}

/// HKDF(chaining_key, input_key_material, 3). With two outputs, it is the first two.
pub open spec fn hkdf(h: HashFns, chaining_key: Bytes, ikm: Bytes) -> (Bytes, Bytes, Bytes) {
    let temp = hmac(h, chaining_key, ikm);
    let one = hmac(h, temp, seq![1u8]);
    let two = hmac(h, temp, one + seq![2u8]);
    (one, two, hmac(h, temp, two + seq![3u8]))
}

/// A key is the first 32 octets of a hash output ("If HASHLEN is 64, then truncates temp_k to 32 bytes").
pub open spec fn as_key(b: Bytes) -> Bytes { b.take(keylen() as int) }

/// REKEY(k), by its default (section 4.2): the first 32 octets of ENCRYPT(k, maxnonce, zerolen, zeros).
pub open spec fn rekey(x: CipherFns, k: Bytes) -> Bytes {
    (x.encrypt)(k, maxnonce(), Seq::empty(), zeros(keylen())).take(keylen() as int)
}

} // verus!
