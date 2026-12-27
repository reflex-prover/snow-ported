//! What the keys and the handshake hash of a session are made of. A key is named by how it was derived: the protocol's name and
//! everything mixed into the chaining key, in order. `key_octets` gives the octets of a named key.
use vstd::prelude::*;
use super::crypto::*;

verus! {

/// One input of the chaining key (section 5.2).
pub enum Mix {
    /// MixKey(input_key_material).
    Key(Bytes),
    /// MixKeyAndHash(input_key_material).
    KeyAndHash(Bytes),
}

pub open spec fn material(m: Mix) -> Bytes {
    match m { Mix::Key(b) => b, Mix::KeyAndHash(b) => b }
}

/// Where a transport key is for: the first key of Split() encrypts from initiator to responder, the second the other way.
pub enum Way { ToResponder, ToInitiator }

pub enum Key {
    /// The cipher key after these inputs. There is none before the first.
    Handshake(Seq<Mix>),
    /// What Split() returns after these inputs.
    Transport(Seq<Mix>, Way),
    /// Rekey() of a key.
    Rekeyed(Box<Key>),
    /// A key the application installs in place of one of the two.
    Manual(Bytes),
}

/// InitializeSymmetric(protocol_name): the first `h` and `ck`.
pub open spec fn start(h: HashFns, name: Bytes) -> Bytes {
    if name.len() <= h.hashlen { padded(name, h.hashlen) } else { (h.hash)(name) }
}

/// The chaining key `ck` after these inputs.
pub open spec fn chain(h: HashFns, name: Bytes, mixed: Seq<Mix>) -> Bytes
    decreases mixed.len(),
{
    if mixed.len() == 0 { start(h, name) } else { hkdf(h, chain(h, name, mixed.drop_last()), material(mixed.last())).0 }
}

/// The handshake hash `h` after these data.
pub open spec fn digest(h: HashFns, name: Bytes, hashed: Seq<Bytes>) -> Bytes
    decreases hashed.len(),
{
    if hashed.len() == 0 { start(h, name) } else { (h.hash)(digest(h, name, hashed.drop_last()) + hashed.last()) }
}

pub open spec fn key_octets(x: Suite, name: Bytes, k: Key) -> Bytes
    decreases k,
{
    match k {
        Key::Handshake(mixed) => {
            let out = hkdf(x.hash, chain(x.hash, name, mixed.drop_last()), material(mixed.last()));
            match mixed.last() { Mix::Key(_) => as_key(out.1), Mix::KeyAndHash(_) => as_key(out.2) }
        },
        Key::Transport(mixed, way) => {
            let out = hkdf(x.hash, chain(x.hash, name, mixed), Seq::empty());
            match way { Way::ToResponder => as_key(out.0), Way::ToInitiator => as_key(out.1) }
        },
        Key::Rekeyed(old) => rekey(x.cipher, key_octets(x, name, *old)),
        Key::Manual(b) => b,
    }
}

/// One use of ENCRYPT.
pub struct Seal {
    pub key: Key,
    pub nonce: nat,
    pub ad: Bytes,
    pub plain: Bytes,
}

pub open spec fn ciphertext(x: Suite, name: Bytes, s: Seal) -> Bytes {
    (x.cipher.encrypt)(key_octets(x, name, s.key), s.nonce, s.ad, s.plain)
}

} // verus!
