//! snow/src/cipherstate.rs.
use vstd::prelude::*;
use super::constants::{CIPHERKEYLEN, TAGLEN};
use super::error::{Error, InitStage, StateProblem};
use super::journal::{self, use_of, At, Journal};
use super::types::{cipher_ok, Cipher};
use super::utils::rest_kept;
use crate::protocol::Noise::crypto::{maxnonce, taglen, Bytes, CipherFns};
use crate::protocol::Noise::schedule::*;
use crate::protocol::Noise::session::{rekey_seal, Channel, Setup};

verus! {

/// It is the session's: it computes its functions, and what it encrypts is written in its ledger.
pub open spec fn cipher_of(x: Box<dyn Cipher>, c: Setup) -> bool { x.fns() == c.suite.cipher && x.ledger() == c.ledger }

/// But for the key, it is as it was.
pub open spec fn rekeyed(x: Box<dyn Cipher>, y: Box<dyn Cipher>) -> bool { x.fns() == y.fns() && x.ledger() == y.ledger() }

/// What a buffer has after a decryption of which `left` is left: that, or after an error what it had before. An error that comes before
/// the decryption leaves the buffer alone. `due`: nothing spoke against the text before.
pub open spec fn left_by_decrypt(r: Result<usize, Error>, out: Bytes, before: Bytes, left: Bytes, due: bool) -> bool {
    match r { Ok(_) => out == left, Err(Error::Decrypt) => out == before || due && out == left, Err(_) => out == before }
}

/// A text of this length can be one that was encrypted, and there is room for what it was.
pub open spec fn roomy(text: Bytes, out: Bytes) -> bool { TAGLEN <= text.len() <= out.len() + TAGLEN }

pub struct CipherState {
    pub cipher: Box<dyn Cipher>, // [port, T5]
    pub n: u64, // [port, T5]
    pub has_key: bool, // [port, T5]
}

impl CipherState {
    /// It holds the key `k` of the session and has counted `n` messages.
    pub open spec fn holds(self, c: Setup, k: Key, n: nat) -> bool {
        cipher_of(self.cipher, c) && self.has_key && self.cipher.key() == key_octets(c.suite, c.name, k) && self.n == n
    }

    pub open spec fn stands(self, c: Setup, x: Channel) -> bool { self.holds(c, x.key, x.n) }

    pub fn new(cipher: Box<dyn Cipher>) -> (r: Self)
        ensures r.cipher == cipher, r.n == 0, !r.has_key,
    {
        Self { cipher, n: 0, has_key: false }
    }

    pub fn name(&self) -> (r: &'static str)
        ensures r@ == self.cipher.called(),
    {
        self.cipher.name()
    }

    pub fn set(&mut self, key: &[u8; CIPHERKEYLEN], n: u64)
        ensures rekeyed(self.cipher, old(self).cipher), self.cipher.key() == key@, self.n == n, self.has_key,
    {
        self.cipher.set(key);
        self.n = n;
        self.has_key = true;
    }

    pub fn encrypt_ad(
        &mut self,
        authtext: &[u8],
        plaintext: &[u8],
        out: &mut [u8],
        Tracked(j): Tracked<&mut Journal>, Ghost(at): Ghost<At>, Ghost(k): Ghost<Key>,
    ) -> (r: Result<usize, Error>)
        requires
            plaintext@.len() + TAGLEN <= usize::MAX,
            old(self).has_key && old(out)@.len() >= plaintext@.len() + TAGLEN && old(self).n < maxnonce() ==> {
                &&& at.next(*old(j), Seal { key: k, nonce: old(self).n as nat, ad: authtext@, plain: plaintext@ })
                &&& old(self).cipher.key() == key_octets(old(j).setup().suite, old(j).setup().name, k)
                &&& cipher_of(old(self).cipher, old(j).setup())
            },
        ensures
            out@.len() == old(out)@.len(), self.cipher == old(self).cipher, self.has_key == old(self).has_key,
            match r {
                Ok(len) => {
                    let x = Seal { key: k, nonce: old(self).n as nat, ad: authtext@, plain: plaintext@ };
                    &&& old(self).has_key && old(out)@.len() >= plaintext@.len() + TAGLEN && old(self).n < maxnonce()
                    &&& self.n == old(self).n + 1 && at.then(*j, x)
                    &&& rest_kept(out@, old(out)@, len as int)
                    &&& len == plaintext@.len() + TAGLEN && out@.take(len as int) == ciphertext(old(j).setup().suite, old(j).setup().name, x)
                },
                Err(e) => {
                    &&& *self == *old(self) && *j == *old(j) && out@ == old(out)@
                    &&& match e {
                        Error::State(StateProblem::MissingKeyMaterial) => !old(self).has_key,
                        Error::Input => old(out)@.len() < plaintext@.len() + TAGLEN,
                        Error::State(StateProblem::Exhausted) => old(self).n == maxnonce(),
                        _ => false,
                    }
                },
            },
    {
        if !self.has_key {
            return Err(StateProblem::MissingKeyMaterial.into());
        } else if out.len() < plaintext.len() + TAGLEN {
            return Err(Error::Input);
        }

        validate_nonce(self.n)?;
        let ghost x = Seal { key: k, nonce: self.n as nat, ad: authtext@, plain: plaintext@ };
        let len = journal::encrypt(&self.cipher, self.n, authtext, plaintext, out, Tracked(j), Ghost(at), Ghost(x)); // [port, T1]

        // We have validated this will not wrap around.
        self.n += 1;

        Ok(len)
    }

    pub fn decrypt_ad(&mut self, authtext: &[u8], ciphertext: &[u8], out: &mut [u8]) -> (r: Result<usize, Error>)
        requires cipher_ok(old(self).cipher.fns()),
        ensures
            rest_kept(out@, old(out)@, ciphertext@.len() as int), self.cipher == old(self).cipher, self.has_key == old(self).has_key,
            left_by_decrypt(r, out@, old(out)@, (self.cipher.fns().left)(self.cipher.key(), old(self).n as nat, authtext@, ciphertext@, old(out)@),
                old(self).has_key && old(self).n < maxnonce() && roomy(ciphertext@, old(out)@)),
            ({
                let plain = (self.cipher.fns().decrypt)(self.cipher.key(), old(self).n as nat, authtext@, ciphertext@);
                match r {
                    Ok(len) => {
                        &&& old(self).has_key && old(self).n < maxnonce() && self.n == old(self).n + 1
                        &&& len <= out@.len() && len + TAGLEN == ciphertext@.len() && plain == Some(out@.take(len as int))
                    },
                    Err(e) => {
                        &&& *self == *old(self)
                        &&& match e {
                            Error::State(StateProblem::MissingKeyMaterial) => !old(self).has_key,
                            Error::Decrypt => match plain { Some(p) => p.len() > out@.len(), None => true },
                            Error::State(StateProblem::Exhausted) => old(self).n == maxnonce(),
                            _ => false,
                        }
                    },
                }
            }),
    {
        if (ciphertext.len() < TAGLEN) || out.len() < (ciphertext.len() - TAGLEN) {
            return Err(Error::Decrypt);
        }

        if !self.has_key {
            return Err(StateProblem::MissingKeyMaterial.into());
        }

        validate_nonce(self.n)?;
        let len = self.cipher.decrypt(self.n, authtext, ciphertext, out)?;

        // We have validated this will not wrap around.
        self.n += 1;

        Ok(len)
    }

    pub fn rekey(&mut self, Tracked(j): Tracked<&mut Journal>, Ghost(at): Ghost<At>, Ghost(k): Ghost<Key>)
        requires at.next(*old(j), rekey_seal(k)), old(self).holds(old(j).setup(), k, old(self).n as nat),
        ensures at.then(*j, rekey_seal(k)), self.holds(old(j).setup(), Key::Rekeyed(Box::new(k)), old(self).n as nat),
    {
        journal::rekey(&mut self.cipher, Tracked(j), Ghost(at), Ghost(k)); // [port, T1]
    }

    pub fn rekey_manually(&mut self, key: &[u8; CIPHERKEYLEN])
        ensures rekeyed(self.cipher, old(self).cipher), self.cipher.key() == key@, self.n == old(self).n, self.has_key == old(self).has_key,
    {
        self.cipher.set(key);
    }

    pub fn nonce(&self) -> (r: u64)
        ensures r == self.n,
    {
        self.n
    }

    pub fn set_nonce(&mut self, nonce: u64)
        ensures self.cipher == old(self).cipher, self.has_key == old(self).has_key, self.n == nonce,
    {
        self.n = nonce;
    }
}

pub struct CipherStates(pub CipherState, pub CipherState);

impl CipherStates {
    pub fn new(initiator: CipherState, responder: CipherState) -> (r: Result<Self, Error>)
        ensures
            match r {
                Ok(x) => x.0 == initiator && x.1 == responder && initiator.cipher.called() == responder.cipher.called(),
                Err(e) => e == Error::Init(InitStage::ValidateCipherTypes) && initiator.cipher.called() != responder.cipher.called(),
            },
    {
        if initiator.name() != responder.name() {
            return Err(InitStage::ValidateCipherTypes.into());
        }

        Ok(CipherStates(initiator, responder))
    }

    pub fn rekey_initiator(&mut self, Tracked(j): Tracked<&mut Journal>, Ghost(at): Ghost<At>, Ghost(k): Ghost<Key>)
        requires at.next(*old(j), rekey_seal(k)), old(self).0.holds(old(j).setup(), k, old(self).0.n as nat),
        ensures at.then(*j, rekey_seal(k)), self.0.holds(old(j).setup(), Key::Rekeyed(Box::new(k)), old(self).0.n as nat), self.1 == old(self).1,
    {
        self.0.rekey(Tracked(j), Ghost(at), Ghost(k));
    }

    pub fn rekey_initiator_manually(&mut self, key: &[u8; CIPHERKEYLEN])
        ensures
            rekeyed(self.0.cipher, old(self).0.cipher), self.0.cipher.key() == key@, self.0.n == old(self).0.n, self.0.has_key == old(self).0.has_key,
            self.1 == old(self).1,
    {
        self.0.rekey_manually(key);
    }

    pub fn rekey_responder(&mut self, Tracked(j): Tracked<&mut Journal>, Ghost(at): Ghost<At>, Ghost(k): Ghost<Key>)
        requires at.next(*old(j), rekey_seal(k)), old(self).1.holds(old(j).setup(), k, old(self).1.n as nat),
        ensures at.then(*j, rekey_seal(k)), self.1.holds(old(j).setup(), Key::Rekeyed(Box::new(k)), old(self).1.n as nat), self.0 == old(self).0,
    {
        self.1.rekey(Tracked(j), Ghost(at), Ghost(k));
    }

    pub fn rekey_responder_manually(&mut self, key: &[u8; CIPHERKEYLEN])
        ensures
            rekeyed(self.1.cipher, old(self).1.cipher), self.1.cipher.key() == key@, self.1.n == old(self).1.n, self.1.has_key == old(self).1.has_key,
            self.0 == old(self).0,
    {
        self.1.rekey_manually(key);
    }
}

pub struct StatelessCipherState {
    pub cipher: Box<dyn Cipher>, // [port, T5]
    pub has_key: bool, // [port, T5]
}

impl StatelessCipherState {
    pub open spec fn holds(self, c: Setup, k: Key) -> bool {
        cipher_of(self.cipher, c) && self.has_key && self.cipher.key() == key_octets(c.suite, c.name, k)
    }

    pub fn encrypt_ad(
        &self,
        nonce: u64,
        authtext: &[u8],
        plaintext: &[u8],
        out: &mut [u8],
        Tracked(j): Tracked<&mut Journal>, Ghost(at): Ghost<At>, Ghost(k): Ghost<Key>,
    ) -> (r: Result<usize, Error>)
        requires
            plaintext@.len() + TAGLEN <= usize::MAX,
            self.has_key && old(out)@.len() >= plaintext@.len() + TAGLEN && nonce < maxnonce() ==> {
                &&& at.next(*old(j), Seal { key: k, nonce: nonce as nat, ad: authtext@, plain: plaintext@ })
                &&& self.cipher.key() == key_octets(old(j).setup().suite, old(j).setup().name, k)
                &&& cipher_of(self.cipher, old(j).setup())
            },
        ensures
            out@.len() == old(out)@.len(),
            match r {
                Ok(len) => {
                    let x = Seal { key: k, nonce: nonce as nat, ad: authtext@, plain: plaintext@ };
                    &&& self.has_key && old(out)@.len() >= plaintext@.len() + TAGLEN && nonce < maxnonce()
                    &&& at.then(*j, x)
                    &&& rest_kept(out@, old(out)@, len as int)
                    &&& len == plaintext@.len() + TAGLEN && out@.take(len as int) == ciphertext(old(j).setup().suite, old(j).setup().name, x)
                },
                Err(e) => {
                    &&& *j == *old(j) && out@ == old(out)@
                    &&& match e {
                        Error::State(StateProblem::MissingKeyMaterial) => !self.has_key,
                        Error::Input => old(out)@.len() < plaintext@.len() + TAGLEN,
                        Error::State(StateProblem::Exhausted) => nonce == maxnonce(),
                        _ => false,
                    }
                },
            },
    {
        if !self.has_key {
            return Err(StateProblem::MissingKeyMaterial.into());
        } else if out.len() < plaintext.len() + TAGLEN {
            return Err(Error::Input);
        }

        validate_nonce(nonce)?;

        let ghost x = Seal { key: k, nonce: nonce as nat, ad: authtext@, plain: plaintext@ };
        Ok(journal::encrypt(&self.cipher, nonce, authtext, plaintext, out, Tracked(j), Ghost(at), Ghost(x))) // [port, T1]
    }

    pub fn decrypt_ad(&self, nonce: u64, authtext: &[u8], ciphertext: &[u8], out: &mut [u8]) -> (r: Result<usize, Error>)
        requires cipher_ok(self.cipher.fns()),
        ensures
            rest_kept(out@, old(out)@, ciphertext@.len() as int),
            left_by_decrypt(r, out@, old(out)@, (self.cipher.fns().left)(self.cipher.key(), nonce as nat, authtext@, ciphertext@, old(out)@),
                self.has_key && nonce < maxnonce() && roomy(ciphertext@, old(out)@)),
            ({
                let plain = (self.cipher.fns().decrypt)(self.cipher.key(), nonce as nat, authtext@, ciphertext@);
                match r {
                    Ok(len) => {
                        &&& self.has_key && nonce < maxnonce()
                        &&& len <= out@.len() && len + TAGLEN == ciphertext@.len() && plain == Some(out@.take(len as int))
                    },
                    Err(e) => match e {
                        Error::State(StateProblem::MissingKeyMaterial) => !self.has_key,
                        Error::Decrypt => match plain { Some(p) => p.len() > out@.len(), None => true },
                        Error::State(StateProblem::Exhausted) => nonce == maxnonce(),
                        _ => false,
                    },
                }
            }),
    {
        if (ciphertext.len() < TAGLEN) || out.len() < (ciphertext.len() - TAGLEN) {
            return Err(Error::Decrypt);
        }

        if !self.has_key {
            return Err(StateProblem::MissingKeyMaterial.into());
        }

        validate_nonce(nonce)?;

        self.cipher.decrypt(nonce, authtext, ciphertext, out)
    }

    pub fn rekey(&mut self, Tracked(j): Tracked<&mut Journal>, Ghost(at): Ghost<At>, Ghost(k): Ghost<Key>)
        requires at.next(*old(j), rekey_seal(k)), old(self).holds(old(j).setup(), k),
        ensures at.then(*j, rekey_seal(k)), self.holds(old(j).setup(), Key::Rekeyed(Box::new(k))),
    {
        journal::rekey(&mut self.cipher, Tracked(j), Ghost(at), Ghost(k)); // [port, T1]
    }

    pub fn rekey_manually(&mut self, key: &[u8; CIPHERKEYLEN])
        ensures rekeyed(self.cipher, old(self).cipher), self.cipher.key() == key@, self.has_key == old(self).has_key,
    {
        self.cipher.set(key);
    }
}

/// Validates that a nonce value has not exceeded the maximum
/// defined by the Noise spec.
fn validate_nonce(current: u64) -> (r: Result<(), Error>)
    ensures match r { Ok(_) => current < maxnonce(), Err(e) => e == Error::State(StateProblem::Exhausted) && current == maxnonce() },
{
    // 2^64-1 is reserved and may not be used in the state machine (5.1).
    //
    // It is used by the default cipher rekey function (4.2).
    if current == u64::MAX {
        Err(Error::State(StateProblem::Exhausted))
    } else {
        Ok(())
    }
}

// [port, T6] `From` as a function, here and below
impl StatelessCipherState {
    pub fn from(other: CipherState) -> (r: Self)
        ensures r.cipher == other.cipher, r.has_key == other.has_key,
    {
        Self { cipher: other.cipher, has_key: other.has_key }
    }
}

pub struct StatelessCipherStates(pub StatelessCipherState, pub StatelessCipherState);

impl StatelessCipherStates {
    pub fn from(other: CipherStates) -> (r: Self)
        ensures r.0.cipher == other.0.cipher, r.0.has_key == other.0.has_key, r.1.cipher == other.1.cipher, r.1.has_key == other.1.has_key,
    {
        StatelessCipherStates(StatelessCipherState::from(other.0), StatelessCipherState::from(other.1)) // [port, T6]
    }
}

impl StatelessCipherStates {
    pub fn rekey_initiator(&mut self, Tracked(j): Tracked<&mut Journal>, Ghost(at): Ghost<At>, Ghost(k): Ghost<Key>)
        requires at.next(*old(j), rekey_seal(k)), old(self).0.holds(old(j).setup(), k),
        ensures at.then(*j, rekey_seal(k)), self.0.holds(old(j).setup(), Key::Rekeyed(Box::new(k))), self.1 == old(self).1,
    {
        self.0.rekey(Tracked(j), Ghost(at), Ghost(k));
    }

    pub fn rekey_initiator_manually(&mut self, key: &[u8; CIPHERKEYLEN])
        ensures
            rekeyed(self.0.cipher, old(self).0.cipher), self.0.cipher.key() == key@, self.0.has_key == old(self).0.has_key,
            self.1 == old(self).1,
    {
        self.0.rekey_manually(key);
    }

    pub fn rekey_responder(&mut self, Tracked(j): Tracked<&mut Journal>, Ghost(at): Ghost<At>, Ghost(k): Ghost<Key>)
        requires at.next(*old(j), rekey_seal(k)), old(self).1.holds(old(j).setup(), k),
        ensures at.then(*j, rekey_seal(k)), self.1.holds(old(j).setup(), Key::Rekeyed(Box::new(k))), self.0 == old(self).0,
    {
        self.1.rekey(Tracked(j), Ghost(at), Ghost(k));
    }

    pub fn rekey_responder_manually(&mut self, key: &[u8; CIPHERKEYLEN])
        ensures
            rekeyed(self.1.cipher, old(self).1.cipher), self.1.cipher.key() == key@, self.1.has_key == old(self).1.has_key,
            self.0 == old(self).0,
    {
        self.1.rekey_manually(key);
    }
}

} // verus!
