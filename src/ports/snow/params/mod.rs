//! snow/src/params/mod.rs: all structures related to Noise parameter definitions (cryptographic primitive choices, protocol
//! patterns/names). Parsing a name is not ported: the host gives the parsed parameters.
use vstd::prelude::*;

pub mod patterns;

pub use self::patterns::{
    DhToken, HandshakeChoice, HandshakeModifier, HandshakeModifierList, HandshakePattern, HandshakeTokens, MessagePatterns, Token,
};

verus! {

/// I recommend you choose `Noise`.
#[derive(Copy, Clone)]
pub enum BaseChoice {
    /// Ole' faithful.
    Noise,
}

/// Which Diffie-Hellman primitive to use. One of `25519` or `448`, per the spec.
#[derive(Copy, Clone)]
pub enum DHChoice {
    /// The Curve25519 elliptic curve.
    Curve25519,
    /// The Curve448 elliptic curve.
    Curve448,
}

/// One of `ChaChaPoly` or `AESGCM`, per the spec.
#[derive(Copy, Clone)]
pub enum CipherChoice {
    /// The ChaCha20Poly1305 AEAD.
    ChaChaPoly,
    /// The XChaCha20Poly1305 AEAD, an extended nonce variant of ChaCha20Poly1305.
    XChaChaPoly,
    /// The AES-GCM AEAD.
    AESGCM,
}

/// One of the supported SHA-family or BLAKE-family hash choices, per the spec.
#[derive(Copy, Clone)]
pub enum HashChoice {
    /// The SHA-256 hash function.
    SHA256,
    /// The SHA-512 hash function.
    SHA512,
    /// The BLAKE2s hash function, designed to be more efficient on 8-bit to 32-bit architectures.
    Blake2s,
    /// The BLAKE2b hash function, designed to be more efficient on 64-bit architectures.
    Blake2b,
    /// The Blake3 hash function.
    Blake3,
}

/// The set of choices (as specified in the Noise spec) that constitute a full protocol definition.
pub struct NoiseParams {
    /// The full pattern string.
    pub name: String,
    /// In this case, always `Noise`.
    pub base: BaseChoice,
    /// The pattern's handshake choice (e.g. `XX`).
    pub handshake: HandshakeChoice,
    /// The pattern's DH choice (e.g. `25519`).
    pub dh: DHChoice,
    /// The pattern's cipher choice (e.g. `AESGCM`).
    pub cipher: CipherChoice,
    /// The pattern's hash choice (e.g. `SHA256`).
    pub hash: HashChoice,
}

impl NoiseParams {
    /// Construct a new `NoiseParams` via specifying enums directly.
    pub fn new(
        name: String,
        base: BaseChoice,
        handshake: HandshakeChoice,
        dh: DHChoice,
        cipher: CipherChoice,
        hash: HashChoice,
    ) -> (r: Self)
        ensures r == (NoiseParams { name, base, handshake, dh, cipher, hash }),
    {
        NoiseParams { name, base, handshake, dh, cipher, hash }
    }
}

} // verus!
