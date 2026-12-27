//! snow/src/symmetricstate.rs.
use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;
use super::cipherstate::{cipher_of, left_by_decrypt, roomy, CipherState};
use super::constants::{CIPHERKEYLEN, MAXHASHLEN, TAGLEN};
use super::error::{Error, StateProblem};
use super::journal::{At, Journal};
use super::types::{cipher_ok, hash_ok, hkdf_input, spent, Hash};
use super::utils::{clean, rest_kept};
use crate::protocol::Noise::crypto::{self, as_key, hkdf, maxnonce, padded, zeros, Bytes, HashFns};
use crate::protocol::Noise::pattern::Token;
use crate::protocol::Noise::schedule::*;
use crate::protocol::Noise::session::{self, decrypt_and_hash, encrypt_and_hash, handshake_hash, keyed, next_seal, opened_text, sealed_text, Setup, State};

verus! {

#[derive(Copy, Clone)]
pub struct SymmetricStateData {
    pub h: [u8; MAXHASHLEN], // [port, T5]
    pub ck: [u8; MAXHASHLEN], // [port, T5]
    pub has_key: bool, // [port, T5]
    // TODO(mcginty): not ideal to store an extra copy of the key, but necessary for checkpointing.
    // Re-evaluate upon a larger API re-work.
    pub cipher_key: [u8; CIPHERKEYLEN], // [port, T5]
}

pub struct SymmetricStateCheckpoint {
    pub inner: SymmetricStateData, // [port, T5]
    pub cipher_n: u64, // [port, T5]
}

impl SymmetricStateData {
    fn default() -> (r: Self) // [port, T6]
        ensures r.h@ == zeros(MAXHASHLEN as nat), !r.has_key, clean(r.cipher_key@, 0),
    {
        let r = SymmetricStateData {
            h: [0_u8; MAXHASHLEN],
            ck: [0_u8; MAXHASHLEN],
            has_key: false,
            cipher_key: [0_u8; CIPHERKEYLEN],
        };
        proof { assert(r.h@ =~= zeros(MAXHASHLEN as nat)); }
        r
    }
}

pub struct SymmetricState {
    pub cipherstate: CipherState, // [port, T5]
    pub hasher: Box<dyn Hash>, // [port, T5]
    pub inner: SymmetricStateData, // [port, T5]
}

/// The chaining key and the handshake hash have HASHLEN octets.
pub proof fn lens(h: HashFns, name: Bytes, mixed: Seq<Mix>, hashed: Seq<Bytes>)
    requires hash_ok(h),
    ensures chain(h, name, mixed).len() == h.hashlen, digest(h, name, hashed).len() == h.hashlen,
{
}

proof fn mixed_key(c: Setup, mixed: Seq<Mix>, m: Mix)
    ensures ({
        let out = hkdf(c.suite.hash, chain(c.suite.hash, c.name, mixed), material(m));
        &&& chain(c.suite.hash, c.name, mixed.push(m)) == out.0
        &&& key_octets(c.suite, c.name, Key::Handshake(mixed.push(m))) == as_key(if m is Key { out.1 } else { out.2 })
    }),
{
    assert(mixed.push(m).drop_last() =~= mixed);
}

proof fn hashed_more(c: Setup, hashed: Seq<Bytes>, b: Bytes)
    ensures digest(c.suite.hash, c.name, hashed.push(b)) == (c.suite.hash.hash)(digest(c.suite.hash, c.name, hashed) + b),
{
    assert(hashed.push(b).drop_last() =~= hashed);
}

/// What a text that is read leaves in the buffer: itself if there is no key yet, and what the host's `decrypt` leaves if there is one.
pub open spec fn left_of_text(c: Setup, s: State, text: Bytes, before: Bytes) -> Bytes {
    if keyed(s) { (c.suite.cipher.left)(key_octets(c.suite, c.name, Key::Handshake(s.mixed)), s.n, handshake_hash(c, s), text, before) }
    else { text + before.skip(text.len() as int) }
}

/// The input of the last MixHash() of a transcript: the hash of what was before, and what it added.
#[verifier::opaque]
pub open spec fn hash_end(c: Setup, hashed: Seq<Bytes>) -> Bytes { digest(c.suite.hash, c.name, hashed.drop_last()) + hashed.last() }

/// The last input of the hash function in the last MixKey() of these, and in Split() after them.
#[verifier::opaque]
pub open spec fn mix_end(c: Setup, mixed: Seq<Mix>) -> Bytes { hkdf_input(c.suite.hash, chain(c.suite.hash, c.name, mixed.drop_last()), material(mixed.last()), 2) }

#[verifier::opaque]
pub open spec fn split_end(c: Setup, mixed: Seq<Mix>) -> Bytes { hkdf_input(c.suite.hash, chain(c.suite.hash, c.name, mixed), Seq::empty(), 2) }

/// The same of the session that has come to `s`.
pub open spec fn last_hashed(c: Setup, s: State) -> Bytes { hash_end(c, s.hashed) }

pub open spec fn last_mixed(c: Setup, s: State) -> Bytes { mix_end(c, s.mixed) }

pub open spec fn last_split(c: Setup, s: State) -> Bytes { split_end(c, s.mixed) }

/// The last input of the hash function when the token `t` has led to `s`: a public key or a pre-shared key is hashed last, a DH output is
/// mixed into the key last, and so is an ephemeral key in a PSK handshake.
pub open spec fn last_input(c: Setup, s: State, t: Token) -> Bytes {
    match t {
        Token::E => if c.pattern.psk { last_mixed(c, s) } else { last_hashed(c, s) },
        Token::S | Token::Psk(_) => last_hashed(c, s),
        _ => last_mixed(c, s),
    }
}

impl SymmetricState {
    /// What is in the objects behind it when a message has come to `s` by the token `t`, if any, and was `old` before: the hash object
    /// has the last input that the protocol gave it, or nothing. Until there is a key, the cipher is the one that it was.
    pub open spec fn worked(self, old: SymmetricState, c: Setup, s: State, t: Option<Token>) -> bool {
        &&& match t { Some(t) => spent(self.hasher.data(), last_input(c, s, t)), None => self.hasher == old.hasher }
        &&& !keyed(s) ==> self.cipherstate == old.cipherstate
    }

    /// It holds what the model says was hashed and mixed so far.
    #[verifier::opaque]
    pub open spec fn stands(self, c: Setup, s: State) -> bool {
        let n = c.suite.hash.hashlen as int;
        &&& hash_ok(c.suite.hash) && cipher_ok(c.suite.cipher)
        &&& self.hasher.fns() == c.suite.hash && cipher_of(self.cipherstate.cipher, c)
        &&& self.inner.h@.take(n) == handshake_hash(c, s)
        &&& self.inner.ck@.take(n) == chain(c.suite.hash, c.name, s.mixed)
        // and nothing else is in the three arrays
        &&& clean(self.inner.h@, n) && clean(self.inner.ck@, n) && (!keyed(s) ==> clean(self.inner.cipher_key@, 0))
        &&& self.inner.has_key == keyed(s)
        &&& keyed(s) ==> self.inner.cipher_key@ == key_octets(c.suite, c.name, Key::Handshake(s.mixed)) && self.cipherstate.holds(c, Key::Handshake(s.mixed), s.n)
    }

    /// Behind the hash there are still zeros.
    pub open spec fn tail_of(self, old: SymmetricState, c: Setup) -> bool { clean(old.inner.h@, c.suite.hash.hashlen as int) ==> clean(self.inner.h@, c.suite.hash.hashlen as int) }

    /// The same in all that a later call reads. Before there is a key, the cipher state is not read; the hasher is reset before each use.
    pub open spec fn as_was(self, old: SymmetricState) -> bool {
        &&& self.inner == old.inner
        &&& self.inner.has_key ==> self.cipherstate.n == old.cipherstate.n && self.cipherstate.has_key && self.cipherstate.cipher.key() == old.cipherstate.cipher.key()
    }

    /// After `mix_hash` it holds one more.
    pub proof fn hashed(self, old: SymmetricState, c: Setup, s: State, data: Bytes)
        requires
            old.stands(c, s), self.hasher.fns() == c.suite.hash, self.inner.h@.take(c.suite.hash.hashlen as int) == digest(c.suite.hash, c.name, s.hashed.push(data)),
            self.cipherstate == old.cipherstate, self.inner == (SymmetricStateData { h: self.inner.h, ..old.inner }), self.tail_of(old, c),
        ensures self.stands(c, session::mix_hash(s, data)),
    {
        reveal(SymmetricState::stands);
    }

    /// Only what was hashed, mixed and counted matters to it.
    pub proof fn same(self, c: Setup, s: State, t: State)
        requires self.stands(c, s), t.hashed == s.hashed, t.mixed == s.mixed, t.n == s.n,
        ensures self.stands(c, t),
    {
        reveal(SymmetricState::stands);
    }

    /// What it holds is what its users ask about.
    pub proof fn shows(self, c: Setup, s: State)
        requires self.stands(c, s),
        ensures
            hash_ok(c.suite.hash), cipher_ok(c.suite.cipher), self.hasher.fns() == c.suite.hash, cipher_of(self.cipherstate.cipher, c),
            self.inner.h@.take(c.suite.hash.hashlen as int) == digest(c.suite.hash, c.name, s.hashed), self.inner.has_key == keyed(s),
    {
        reveal(SymmetricState::stands);
    }

    pub fn new(cipherstate: CipherState, hasher: Box<dyn Hash>) -> (r: SymmetricState)
        ensures r.cipherstate == cipherstate, r.hasher == hasher, r.inner.h@ == zeros(MAXHASHLEN as nat), clean(r.inner.cipher_key@, 0),
    {
        SymmetricState { cipherstate, hasher, inner: SymmetricStateData::default() }
    }

    pub fn initialize(&mut self, handshake_name: &str, Ghost(c): Ghost<Setup>)
        requires
            hash_ok(c.suite.hash), cipher_ok(c.suite.cipher), c.name == handshake_name.spec_bytes(),
            old(self).hasher.fns() == c.suite.hash, cipher_of(old(self).cipherstate.cipher, c), old(self).inner.h@ == zeros(MAXHASHLEN as nat), clean(old(self).inner.cipher_key@, 0),
        ensures forall|s: State| s.mixed.len() == 0 && s.hashed.len() == 0 ==> self.stands(c, s), self.cipherstate == old(self).cipherstate,
    {
        proof { reveal(SymmetricState::stands); }
        let name = handshake_name.as_bytes(); // [port, T3]
        proof { assert(name.len() <= usize::MAX); }
        if handshake_name.len() <= self.hasher.hash_len() {
            self.inner.h[..name.len()].copy_from_slice(name); // [port, T3]
            proof { assert(self.inner.h@.take(c.suite.hash.hashlen as int) =~= padded(c.name, c.suite.hash.hashlen)); }
        } else {
            self.hasher.reset();
            self.hasher.input(name); // [port, T3]
            proof { assert(self.hasher.data() =~= c.name); }
            self.hasher.result(&mut self.inner.h);
            proof { assert(self.inner.h@.take(c.suite.hash.hashlen as int) =~= (c.suite.hash.hash)(c.name)); }
        }
        self.inner.ck = self.inner.h; // [port, T3]
        self.inner.has_key = false;
    }

    pub fn mix_key(&mut self, data: &[u8], Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>)
        requires old(self).stands(c, s),
        ensures self.stands(c, session::mix_key(s, data@)), spent(self.hasher.data(), last_mixed(c, session::mix_key(s, data@))),
    {
        proof { reveal(SymmetricState::stands); }
        let hash_len = self.hasher.hash_len();
        let mut hkdf_output = ([0_u8; MAXHASHLEN], [0_u8; MAXHASHLEN]);
        self.hasher.hkdf(
            &self.inner.ck[..hash_len],
            data,
            2,
            &mut hkdf_output.0,
            &mut hkdf_output.1,
            &mut [],
        );

        // TODO(mcginty): use `split_array_ref` once stable to avoid memory inefficiency
        let mut cipher_key = [0_u8; CIPHERKEYLEN];
        cipher_key.copy_from_slice(&hkdf_output.1[..CIPHERKEYLEN]);

        self.inner.ck = hkdf_output.0;
        self.cipherstate.set(&cipher_key, 0);
        self.inner.cipher_key = cipher_key;
        self.inner.has_key = true;
        proof {
            let out = hkdf(c.suite.hash, chain(c.suite.hash, c.name, s.mixed), data@);
            mixed_key(c, s.mixed, Mix::Key(data@));
            assert(self.inner.ck@.take(hash_len as int) =~= out.0);
            assert(cipher_key@ =~= as_key(out.1));
            reveal(mix_end);
            assert(s.mixed.push(Mix::Key(data@)).drop_last() =~= s.mixed);
        }
    }

    pub fn mix_hash(&mut self, data: &[u8], Ghost(c): Ghost<Setup>, Ghost(hashed): Ghost<Seq<Bytes>>)
        requires
            hash_ok(c.suite.hash), old(self).hasher.fns() == c.suite.hash,
            old(self).inner.h@.take(c.suite.hash.hashlen as int) == digest(c.suite.hash, c.name, hashed),
        ensures
            self.hasher.fns() == c.suite.hash, self.inner.h@.take(c.suite.hash.hashlen as int) == digest(c.suite.hash, c.name, hashed.push(data@)),
            self.cipherstate == old(self).cipherstate, self.inner == (SymmetricStateData { h: self.inner.h, ..old(self).inner }), self.tail_of(*old(self), c),
            spent(self.hasher.data(), hash_end(c, hashed.push(data@))),
    {
        let hash_len = self.hasher.hash_len();
        self.hasher.reset();
        self.hasher.input(&self.inner.h[..hash_len]);
        self.hasher.input(data);
        proof { assert(self.hasher.data() =~= digest(c.suite.hash, c.name, hashed) + data@); hashed_more(c, hashed, data@); }
        proof { reveal(hash_end); assert(hashed.push(data@).drop_last() =~= hashed); }
        self.hasher.result(&mut self.inner.h);
        proof { assert(self.inner.h@.take(hash_len as int) =~= digest(c.suite.hash, c.name, hashed.push(data@))); }
    }

    pub fn mix_key_and_hash(&mut self, data: &[u8], Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>)
        requires old(self).stands(c, s),
        ensures self.stands(c, session::mix_key_and_hash(c, s, data@)), spent(self.hasher.data(), last_hashed(c, session::mix_key_and_hash(c, s, data@))),
    {
        proof { reveal(SymmetricState::stands); }
        let hash_len = self.hasher.hash_len();
        let mut hkdf_output = ([0_u8; MAXHASHLEN], [0_u8; MAXHASHLEN], [0_u8; MAXHASHLEN]);
        self.hasher.hkdf(
            &self.inner.ck[..hash_len],
            data,
            3,
            &mut hkdf_output.0,
            &mut hkdf_output.1,
            &mut hkdf_output.2,
        );
        let ghost out = hkdf(c.suite.hash, chain(c.suite.hash, c.name, s.mixed), data@);
        self.inner.ck = hkdf_output.0;
        proof {
            mixed_key(c, s.mixed, Mix::KeyAndHash(data@));
            assert(self.inner.ck@.take(hash_len as int) =~= out.0);
            assert(hkdf_output.1@.take(hash_len as int) =~= out.1);
        }
        self.mix_hash(&hkdf_output.1[..hash_len], Ghost(c), Ghost(s.hashed));

        // TODO(mcginty): use `split_array_ref` once stable to avoid memory inefficiency
        let mut cipher_key = [0_u8; CIPHERKEYLEN];
        cipher_key.copy_from_slice(&hkdf_output.2[..CIPHERKEYLEN]);
        self.cipherstate.set(&cipher_key, 0);
        self.inner.cipher_key = cipher_key;
        self.inner.has_key = true;
        proof { assert(cipher_key@ =~= as_key(out.2)); }
    }

    pub fn has_key(&self) -> (r: bool)
        ensures r == self.inner.has_key,
    {
        self.inner.has_key
    }

    /// Encrypt a message and mixes in the hash of the output
    pub fn encrypt_and_mix_hash(
        &mut self,
        plaintext: &[u8],
        out: &mut [u8],
        Tracked(j): Tracked<&mut Journal>, Ghost(at): Ghost<At>, Ghost(s): Ghost<State>,
    ) -> (r: Result<usize, Error>)
        requires
            old(self).stands(old(j).setup(), s), plaintext@.len() + TAGLEN <= usize::MAX,
            keyed(s) && old(out)@.len() >= plaintext@.len() + TAGLEN && s.n < maxnonce() ==> at.next(*old(j), next_seal(old(j).setup(), s, plaintext@)),
        ensures
            out@.len() == old(out)@.len(),
            ({
                let c = old(j).setup();
                match r {
                    Ok(len) => {
                        &&& self.stands(c, encrypt_and_hash(c, s, plaintext@)) && rest_kept(out@, old(out)@, len as int)
                        &&& len <= out@.len() && out@.take(len as int) == sealed_text(c, s, plaintext@)
                        &&& len == plaintext@.len() + if keyed(s) { TAGLEN as int } else { 0 }
                        &&& if keyed(s) { at.then(*j, next_seal(c, s, plaintext@)) } else { *j == *old(j) && self.cipherstate == old(self).cipherstate }
                        &&& spent(self.hasher.data(), last_hashed(c, encrypt_and_hash(c, s, plaintext@)))
                    },
                    Err(e) => {
                        &&& self.stands(c, s) && *self == *old(self) && *j == *old(j) && out@ == old(out)@
                        &&& match e {
                            Error::Input => old(out)@.len() < plaintext@.len() + if keyed(s) { TAGLEN as int } else { 0 },
                            Error::State(StateProblem::Exhausted) => keyed(s) && s.n == maxnonce(),
                            _ => false,
                        }
                    },
                }
            }),
    {
        proof { reveal(SymmetricState::stands); }
        let ghost c = j.setup();
        let hash_len = self.hasher.hash_len();
        let output_len = if self.inner.has_key {
            self.cipherstate.encrypt_ad(&self.inner.h[..hash_len], plaintext, out, Tracked(j), Ghost(at), Ghost(Key::Handshake(s.mixed)))? // [port, T1]
        } else {
            if out.len() < plaintext.len() {
                return Err(Error::Input);
            }
            out[..plaintext.len()].copy_from_slice(plaintext); // [port, T3]
            proof { assert(out@.take(plaintext@.len() as int) =~= plaintext@); }
            plaintext.len()
        };
        self.mix_hash(&out[..output_len], Ghost(c), Ghost(s.hashed));
        Ok(output_len)
    }

    pub fn decrypt_and_mix_hash(&mut self, data: &[u8], out: &mut [u8], Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>) -> (r: Result<usize, Error>)
        requires old(self).stands(c, s),
        ensures
            rest_kept(out@, old(out)@, data@.len() as int), left_by_decrypt(r, out@, old(out)@, left_of_text(c, s, data@, old(out)@), keyed(s) && roomy(data@, old(out)@)),
            match r {
                Ok(len) => {
                    &&& self.stands(c, decrypt_and_hash(s, data@))
                    &&& len <= out@.len() && opened_text(c, s, data@) == Some(out@.take(len as int))
                    &&& data@.len() == len + if keyed(s) { TAGLEN as int } else { 0 }
                    &&& spent(self.hasher.data(), last_hashed(c, decrypt_and_hash(s, data@))) && (!keyed(s) ==> self.cipherstate == old(self).cipherstate)
                },
                Err(e) => {
                    &&& self.stands(c, s) && *self == *old(self)
                    &&& match e {
                        Error::Decrypt => match opened_text(c, s, data@) { Some(p) => p.len() > out@.len(), None => true },
                        Error::State(StateProblem::Exhausted) => keyed(s) && s.n == maxnonce(),
                        _ => false,
                    }
                },
            },
    {
        proof { reveal(SymmetricState::stands); }
        let hash_len = self.hasher.hash_len();
        let payload_len = if self.inner.has_key {
            self.cipherstate.decrypt_ad(&self.inner.h[..hash_len], data, out)?
        } else {
            if out.len() < data.len() {
                return Err(Error::Decrypt);
            }
            out[..data.len()].copy_from_slice(data); // [port, T3]
            proof { assert(out@.take(data@.len() as int) =~= data@); assert(out@ =~= data@ + old(out)@.skip(data@.len() as int)); }
            data.len()
        };
        self.mix_hash(data, Ghost(c), Ghost(s.hashed));
        Ok(payload_len)
    }

    pub fn split(&mut self, child1: &mut CipherState, child2: &mut CipherState, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>)
        requires old(self).stands(c, s), cipher_of(old(child1).cipher, c), cipher_of(old(child2).cipher, c),
        ensures
            self.stands(c, s), child1.stands(c, session::split(s).0), child2.stands(c, session::split(s).1),
            self.cipherstate == old(self).cipherstate, spent(self.hasher.data(), last_split(c, s)),
    {
        proof { reveal(SymmetricState::stands); }
        let mut hkdf_output = ([0_u8; MAXHASHLEN], [0_u8; MAXHASHLEN]);
        self.split_raw(&mut hkdf_output.0, &mut hkdf_output.1, Ghost(c), Ghost(s));

        // TODO(mcginty): use `split_array_ref` once stable to avoid memory inefficiency
        let mut cipher_keys = ([0_u8; CIPHERKEYLEN], [0_u8; CIPHERKEYLEN]);
        cipher_keys.0.copy_from_slice(&hkdf_output.0[..CIPHERKEYLEN]);
        cipher_keys.1.copy_from_slice(&hkdf_output.1[..CIPHERKEYLEN]);
        proof {
            let out = hkdf(c.suite.hash, chain(c.suite.hash, c.name, s.mixed), Seq::empty());
            assert(cipher_keys.0@ =~= as_key(out.0));
            assert(cipher_keys.1@ =~= as_key(out.1));
        }
        child1.set(&cipher_keys.0, 0);
        child2.set(&cipher_keys.1, 0);
    }

    pub fn split_raw(&mut self, out1: &mut [u8], out2: &mut [u8], Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>)
        requires old(self).stands(c, s), old(out1)@.len() == MAXHASHLEN, old(out2)@.len() == MAXHASHLEN,
        ensures
            self.stands(c, s), out1@.len() == MAXHASHLEN, out2@.len() == MAXHASHLEN,
            self.cipherstate == old(self).cipherstate, spent(self.hasher.data(), last_split(c, s)),
            ({
                let out = hkdf(c.suite.hash, chain(c.suite.hash, c.name, s.mixed), Seq::empty());
                let n = c.suite.hash.hashlen as int;
                out1@.take(n) == out.0 && out2@.take(n) == out.1
            }),
    {
        proof { reveal(SymmetricState::stands); }
        let hash_len = self.hasher.hash_len();
        proof { assert forall|b: Bytes| b.len() == 0 implies #[trigger] hkdf(c.suite.hash, chain(c.suite.hash, c.name, s.mixed), b) == hkdf(c.suite.hash, chain(c.suite.hash, c.name, s.mixed), Seq::empty()) by { assert(b =~= Seq::empty()); } }
        proof { reveal(split_end); assert forall|b: Bytes| b.len() == 0 implies #[trigger] hkdf_input(c.suite.hash, chain(c.suite.hash, c.name, s.mixed), b, 2) == last_split(c, s) by { assert(b =~= Seq::empty()); } }
        self.hasher.hkdf(&self.inner.ck[..hash_len], &[0_u8; 0], 2, out1, out2, &mut []);
        proof {
            let out = hkdf(c.suite.hash, chain(c.suite.hash, c.name, s.mixed), Seq::empty());
            assert(out1@.take(hash_len as int) =~= out.0);
            assert(out2@.take(hash_len as int) =~= out.1);
        }
    }

    pub fn handshake_hash(&self, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>) -> (r: &[u8])
        requires self.stands(c, s),
        ensures r@ == handshake_hash(c, s),
    {
        proof { reveal(SymmetricState::stands); }
        let hash_len = self.hasher.hash_len();
        &self.inner.h[..hash_len]
    }
}

// [port, T6] `Checkpoint` as functions
impl SymmetricState {
    pub fn checkpoint(&self) -> (r: SymmetricStateCheckpoint)
        ensures r.inner == self.inner, r.cipher_n == self.cipherstate.n,
    {
        SymmetricStateCheckpoint { inner: self.inner, cipher_n: self.cipherstate.nonce() }
    }

    /// Back to the state in which the checkpoint was taken, from any later one.
    pub fn restore(&mut self, checkpoint: SymmetricStateCheckpoint, Ghost(c): Ghost<Setup>, Ghost(at): Ghost<SymmetricState>, Ghost(s): Ghost<State>)
        requires
            at.stands(c, s), checkpoint.inner == at.inner, checkpoint.cipher_n == at.cipherstate.n,
            old(self).hasher.fns() == c.suite.hash, cipher_of(old(self).cipherstate.cipher, c),
        ensures self.stands(c, s), self.as_was(at), self.hasher == old(self).hasher, !keyed(s) ==> self.cipherstate == old(self).cipherstate,
    {
        proof { reveal(SymmetricState::stands); }
        self.inner = checkpoint.inner;
        if checkpoint.inner.has_key {
            self.cipherstate.set(&checkpoint.inner.cipher_key, checkpoint.cipher_n);
        }
    }
}

} // verus!
