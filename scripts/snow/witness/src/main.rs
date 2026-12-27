//! snow: a handshake message that fails after its static key was encrypted encrypts that key again, under the same key and nonce, when the
//! application writes the message once more. Uses only snow's public API: a resolver that records each call of `Cipher::encrypt`.
use std::sync::{Arc, Mutex};

#[derive(Clone, PartialEq, Debug)]
struct Use { key: [u8; 32], nonce: u64, ad: Vec<u8>, plaintext: Vec<u8>, ciphertext: Vec<u8> }
type Log = Arc<Mutex<Vec<Use>>>;

macro_rules! version { ($module:ident, $name:ident, $octets:ty, [$($ok:tt)*]) => { mod $module {
    use super::*;
    use $name::{params::*, resolvers::{CryptoResolver, DefaultResolver}, types::{Cipher, Dh, Hash, Random}, Builder, Error};
    struct Recording { inner: Box<dyn Cipher>, key: [u8; 32], log: Log }
    impl Cipher for Recording {
        fn name(&self) -> &'static str { self.inner.name() }
        fn set(&mut self, key: &$octets) { self.key = key[..32].try_into().unwrap(); self.inner.set(key) }
        fn encrypt(&self, nonce: u64, ad: &[u8], plaintext: &[u8], out: &mut [u8]) -> usize {
            let n = self.inner.encrypt(nonce, ad, plaintext, out);
            self.log.lock().unwrap().push(Use { key: self.key, nonce, ad: ad.to_vec(), plaintext: plaintext.to_vec(), ciphertext: out[..n].to_vec() });
            n
        }
        fn decrypt(&self, nonce: u64, ad: &[u8], text: &[u8], out: &mut [u8]) -> Result<usize, Error> { self.inner.decrypt(nonce, ad, text, out) }
    }
    struct Resolver(Log);
    impl CryptoResolver for Resolver {
        fn resolve_rng(&self) -> Option<Box<dyn Random>> { DefaultResolver.resolve_rng() }
        fn resolve_dh(&self, c: &DHChoice) -> Option<Box<dyn Dh>> { DefaultResolver.resolve_dh(c) }
        fn resolve_hash(&self, c: &HashChoice) -> Option<Box<dyn Hash>> { DefaultResolver.resolve_hash(c) }
        fn resolve_cipher(&self, c: &CipherChoice) -> Option<Box<dyn Cipher>> {
            DefaultResolver.resolve_cipher(c).map(|inner| Box::new(Recording { inner, key: [0; 32], log: self.0.clone() }) as _)
        }
    }
    /// Message 3 of XX, first into a buffer of `first` bytes, then into one that is large enough.
    pub fn run(first: usize) {
        let params: NoiseParams = "Noise_XX_25519_ChaChaPoly_BLAKE2s".parse().unwrap();
        let (a, b) = (Builder::new(params.clone()).generate_keypair().unwrap(), Builder::new(params.clone()).generate_keypair().unwrap());
        let log = Log::default();
        let mut i = Builder::with_resolver(params.clone(), Box::new(Resolver(log.clone()))).local_private_key(&a.private)$($ok)*.build_initiator().unwrap();
        let mut r = Builder::new(params).local_private_key(&b.private)$($ok)*.build_responder().unwrap();
        let (mut m, mut p) = ([0; 1024], [0; 1024]);
        let n = i.write_message(b"", &mut m).unwrap();
        r.read_message(&m[..n], &mut p).unwrap();
        let n = r.write_message(b"", &mut m).unwrap();
        i.read_message(&m[..n], &mut p).unwrap();
        log.lock().unwrap().clear();

        let refused = i.write_message(b"first payload", &mut vec![0; first]).unwrap_err();
        let n = i.write_message(b"second payload", &mut m).unwrap();
        let k = r.read_message(&m[..n], &mut p).unwrap();
        println!("{}, a first buffer of {first} bytes: refused with {refused:?}; the peer then read {:?}", stringify!($name), std::str::from_utf8(&p[..k]).unwrap());
        let log = log.lock().unwrap();
        for (n, u) in log.iter().enumerate() {
            println!("  encryption {n}: key {:02x}{:02x}.., nonce {}, {} bytes of plaintext (the static key: {})", u.key[0], u.key[1], u.nonce, u.plaintext.len(), u.plaintext == a.public);
        }
        let mut pairs = 0;
        for (n, u) in log.iter().enumerate() { for v in &log[..n] { if (u.key, u.nonce) == (v.key, v.nonce) {
            pairs += 1;
            println!("  one key and nonce twice; same associated data: {}, same plaintext: {}, same ciphertext: {}", u.ad == v.ad, u.plaintext == v.plaintext, u.ciphertext == v.ciphertext);
        } } }
        println!("  pairs of encryptions with one key and nonce: {pairs}");
    }
} } }
version!(on_release, release, [u8; 32], [.unwrap()]);
version!(on_main, main, [u8; 32], [.unwrap()]);
version!(on_older, older, [u8], []);

fn main() {
    for first in [0, 60] { on_release::run(first); on_main::run(first); on_older::run(first); }
}
