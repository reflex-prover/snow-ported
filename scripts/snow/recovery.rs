// What unmodified snow does after an error, on each of its error and restore paths (docs/ghost-log/snow/recovery-paths.md).
//
// 1. F1, at the pin and at upstream's main of 2026-12-25: a message that fails after its static key was encrypted, then succeeds, uses
//    one key and nonce twice. The two texts and their additional data are the same.
// 2. GHSA-hxgq-9wwm-g797, on release 0.10.0: the same retry uses a key and nonce for two different texts. Fixed at the pin.
// 3. At the pin, a session in which every call is preceded by every call that must fail ends with the same messages, transcript hash and
//    transport keys as one without errors.
#![allow(dead_code)]
use std::sync::{Arc, Mutex};

#[derive(Clone, PartialEq, Debug)]
struct Use { key: [u8; 32], nonce: u64, ad: Vec<u8>, plain: Vec<u8> }

/// Pairs of encryptions with one key and nonce, and whether text and additional data are the same too.
fn reuses(v: &[Use]) -> Vec<bool> {
    let mut out = Vec::new();
    for (i, a) in v.iter().enumerate() {
        for b in &v[..i] {
            if (a.key, a.nonce) == (b.key, b.nonce) { out.push((&a.ad, &a.plain) == (&b.ad, &b.plain)); }
        }
    }
    out
}

macro_rules! version { ($name:ident, $snow:ident) => { mod $name {
    use super::*;
    use $snow::{params as p, resolvers::{CryptoResolver, DefaultResolver}, types::{Cipher, Dh, Hash, Random}, Builder, Error, HandshakeState};

    pub struct Counted { x: Box<dyn Cipher>, key: [u8; 32], log: Arc<Mutex<Vec<Use>>> }
    impl Cipher for Counted {
        fn name(&self) -> &'static str { self.x.name() }
        fn set(&mut self, key: &[u8; 32]) { self.key = *key; self.x.set(key) }
        fn encrypt(&self, nonce: u64, ad: &[u8], plain: &[u8], out: &mut [u8]) -> usize {
            self.log.lock().unwrap().push(Use { key: self.key, nonce, ad: ad.to_vec(), plain: plain.to_vec() });
            self.x.encrypt(nonce, ad, plain, out)
        }
        fn decrypt(&self, nonce: u64, ad: &[u8], text: &[u8], out: &mut [u8]) -> Result<usize, Error> { self.x.decrypt(nonce, ad, text, out) }
    }
    /// A DH and a generator that fail while the switch is on.
    pub struct Moody { x: Box<dyn Dh>, off: Arc<Mutex<bool>> }
    impl Dh for Moody {
        fn name(&self) -> &'static str { self.x.name() }
        fn pub_len(&self) -> usize { self.x.pub_len() }
        fn priv_len(&self) -> usize { self.x.priv_len() }
        fn set(&mut self, k: &[u8]) { self.x.set(k) }
        fn generate(&mut self, rng: &mut dyn Random) -> Result<(), Error> { self.x.generate(rng) }
        fn pubkey(&self) -> &[u8] { self.x.pubkey() }
        fn privkey(&self) -> &[u8] { self.x.privkey() }
        fn dh(&self, k: &[u8], out: &mut [u8]) -> Result<(), Error> { if *self.off.lock().unwrap() { Err(Error::Dh) } else { self.x.dh(k, out) } }
    }
    struct Fixed(u8, Arc<Mutex<bool>>);
    impl Random for Fixed {
        fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), Error> { if *self.1.lock().unwrap() { return Err(Error::Rng); } dest.fill(self.0); Ok(()) }
    }
    struct Host { log: Arc<Mutex<Vec<Use>>>, off: Arc<Mutex<bool>>, byte: u8 }
    impl CryptoResolver for Host {
        fn resolve_rng(&self) -> Option<Box<dyn Random>> { Some(Box::new(Fixed(self.byte, self.off.clone()))) }
        fn resolve_dh(&self, c: &p::DHChoice) -> Option<Box<dyn Dh>> { DefaultResolver.resolve_dh(c).map(|x| Box::new(Moody { x, off: self.off.clone() }) as _) }
        fn resolve_hash(&self, c: &p::HashChoice) -> Option<Box<dyn Hash>> { DefaultResolver.resolve_hash(c) }
        fn resolve_cipher(&self, c: &p::CipherChoice) -> Option<Box<dyn Cipher>> {
            DefaultResolver.resolve_cipher(c).map(|x| Box::new(Counted { x, key: [0; 32], log: self.log.clone() }) as _)
        }
    }

    pub struct Party { pub h: HandshakeState, pub log: Arc<Mutex<Vec<Use>>>, pub off: Arc<Mutex<bool>> }
    impl Party {
        pub fn new(name: &str, byte: u8, psk: Option<(u8, [u8; 32])>) -> Party {
            let (log, off) = (Arc::new(Mutex::new(Vec::new())), Arc::new(Mutex::new(false)));
            let s = [byte ^ 0xF0; 32];
            let host = Host { log: log.clone(), off: off.clone(), byte };
            let mut b = Builder::with_resolver(name.parse().unwrap(), Box::new(host)).local_private_key(&s).unwrap();
            if let Some((n, k)) = &psk { b = b.psk(*n, k).unwrap(); }
            let h = if byte == 1 { b.build_initiator() } else { b.build_responder() }.unwrap();
            Party { h, log, off }
        }
        pub fn write(&mut self, payload: &[u8], room: usize) -> Result<Vec<u8>, String> {
            let mut b = vec![0; room];
            self.h.write_message(payload, &mut b).map(|n| b[..n].to_vec()).map_err(|e| format!("{e:?}"))
        }
        pub fn read(&mut self, message: &[u8], room: usize) -> Result<Vec<u8>, String> {
            let mut b = vec![0; room];
            self.h.read_message(message, &mut b).map(|n| b[..n].to_vec()).map_err(|e| format!("{e:?}"))
        }
        pub fn used(&self) -> Vec<Use> { self.log.lock().unwrap().clone() }
    }

    /// Up to the third message of XX, which is "-> s, se" and a payload; it has 48 octets of static key and 16 of tag besides that.
    pub fn at_third(name: &str, psk: Option<(u8, [u8; 32])>) -> (Party, Party) {
        let (mut a, mut b) = (Party::new(name, 1, psk), Party::new(name, 2, Some((3, [9; 32])).filter(|_| name.contains("psk"))));
        let m = a.write(b"one", 200).unwrap();
        assert_eq!(b.read(&m, 200).unwrap(), b"one");
        let m = b.write(b"two", 200).unwrap();
        assert_eq!(a.read(&m, 200).unwrap(), b"two");
        (a, b)
    }

    /// The buffer has room for the static key and not for the payload; then it has.
    pub fn short_buffer() -> (Vec<bool>, bool) {
        let (mut a, mut b) = at_third("Noise_XX_25519_ChaChaPoly_SHA256", None);
        assert_eq!(a.write(b"three", 60).unwrap_err(), "Input");
        let m = a.write(b"three", 200).unwrap();
        (reuses(&a.used()), b.read(&m, 200).as_deref() == Ok(b"three"))
    }
    /// The DH function fails once.
    pub fn failing_dh() -> (Vec<bool>, bool) {
        let (mut a, mut b) = at_third("Noise_XX_25519_ChaChaPoly_SHA256", None);
        *a.off.lock().unwrap() = true;
        assert_eq!(a.write(b"three", 200).unwrap_err(), "Dh");
        *a.off.lock().unwrap() = false;
        let m = a.write(b"three", 200).unwrap();
        (reuses(&a.used()), b.read(&m, 200).as_deref() == Ok(b"three"))
    }
    /// The pre-shared key is given after the first attempt.
    pub fn late_psk() -> (Vec<bool>, bool) {
        let (mut a, mut b) = at_third("Noise_XXpsk3_25519_ChaChaPoly_SHA256", None);
        assert_eq!(a.write(b"three", 200).unwrap_err(), "State(MissingPsk)");
        a.h.set_psk(3, &[9; 32]).unwrap();
        let m = a.write(b"three", 200).unwrap();
        (reuses(&a.used()), b.read(&m, 200).as_deref() == Ok(b"three"))
    }
} } }
version!(pin, snow);
version!(head, snow_head);
version!(old, snow_0_10_0);

/// Everything that a session shows: its messages, its hash, and what the transport phase encrypts with.
#[derive(PartialEq, Debug)]
struct Shown { messages: Vec<Vec<u8>>, hash: Vec<u8>, keys: Vec<([u8; 32], u64)> }

/// A whole session of XXpsk0 at the pin. With `faults`, each call comes after the calls that must fail in the same state.
fn session(faults: bool) -> (Shown, usize) {
    let mut failed = 0;
    let mut check = |got: Result<Vec<u8>, String>, want: &str| { assert_eq!(got.unwrap_err(), want); failed += 1; };
    let name = "Noise_XXpsk0+psk3_25519_ChaChaPoly_SHA256";
    let mut p = [pin::Party::new(name, 1, Some((0, [8; 32]))), pin::Party::new(name, 2, Some((0, [8; 32])))];
    let mut messages = Vec::new();
    for turn in 0..3 {
        let (w, r) = (turn % 2, 1 - turn % 2);
        if faults {
            check(p[w].read(&[0; 100], 200), "State(NotTurnToRead)");
            check(p[r].write(b"", 200), "State(NotTurnToWrite)");
            // too little room: for the first key, for a later part, and for the payload
            check(p[w].write(b"payload", 20), "Input");
            check(p[w].write(b"payload", [50, 100, 70][turn]), if turn == 2 { "State(MissingPsk)" } else { "Input" });
            check(p[w].write(&[0; 65_530], 70_000), if turn == 2 { "State(MissingPsk)" } else { "Input" });
            if turn > 0 {
                *p[w].off.lock().unwrap() = true;
                check(p[w].write(b"payload", 200), if turn == 1 { "Rng" } else { "Dh" });
                *p[w].off.lock().unwrap() = false;
            }
            assert!(p[w].h.set_psk(3, &[1; 31]).is_err() && p[w].h.set_psk(10, &[1; 32]).is_err());
        }
        if turn == 2 { p[w].h.set_psk(3, &[9; 32]).unwrap(); }
        let m = p[w].write(b"payload", 200).unwrap();
        if faults {
            check(p[r].read(&[0; 65_536], 70_000), "Input");
            check(p[r].read(&m[..10], 200), "Input");
            check(p[r].read(&m[..40], 200), ["Decrypt", "Input", "Input"][turn]);
            let mut n = m.clone();
            *n.last_mut().unwrap() ^= 1;
            check(p[r].read(&n, 200), if turn == 2 { "State(MissingPsk)" } else { "Decrypt" });
            check(p[r].read(&m, 3), if turn == 2 { "State(MissingPsk)" } else { "Decrypt" });
            if turn > 0 {
                n[if turn == 1 { 40 } else { 4 }] ^= 1;
                check(p[r].read(&n, 200), "Decrypt");
                *p[r].off.lock().unwrap() = true;
                check(p[r].read(&m, 200), "Dh");
                *p[r].off.lock().unwrap() = false;
            }
        }
        if turn == 2 { p[r].h.set_psk(3, &[9; 32]).unwrap(); }
        assert_eq!(p[r].read(&m, 200).unwrap(), b"payload");
        messages.push(m);
    }
    if faults {
        check(p[0].write(b"", 200), "State(NotTurnToWrite)");
        check(p[0].read(&[0; 9], 200), "State(HandshakeAlreadyFinished)");
        check(p[1].write(b"", 200), "State(HandshakeAlreadyFinished)");
        check(p[1].read(&[0; 9], 200), "State(NotTurnToRead)");
    }
    let hash = p[0].h.get_handshake_hash().to_vec();
    assert_eq!(hash, p[1].h.get_handshake_hash());
    let logs = [p[0].log.clone(), p[1].log.clone()];
    let start: Vec<usize> = logs.iter().map(|l| l.lock().unwrap().len()).collect();
    let [a, b] = p;
    let (mut a, mut b) = (a.h.into_transport_mode().unwrap(), b.h.into_transport_mode().unwrap());
    let (mut m, mut out) = ([0; 100], [0; 100]);
    for k in 0..3 {
        for flip in [false, true] {
            let (x, y) = if flip { (&mut b, &mut a) } else { (&mut a, &mut b) };
            if faults {
                assert!(x.write_message(b"hello", &mut m[..20]).is_err() && x.write_message(&[0; 65_530], &mut vec![0; 70_000]).is_err());
            }
            let n = x.write_message(b"hello", &mut m).unwrap();
            if faults {
                m[2] ^= 1;
                assert!(y.read_message(&m[..n], &mut out).is_err() && y.read_message(&m[..n - 1], &mut out).is_err());
                m[2] ^= 1;
                assert!(y.read_message(&m[..n], &mut out[..4]).is_err() && y.read_message(&m[..12], &mut out).is_err());
                assert_eq!(y.receiving_nonce(), k);
                y.set_receiving_nonce(u64::MAX);
                assert_eq!(format!("{:?}", y.read_message(&m[..n], &mut out).unwrap_err()), "State(Exhausted)");
                assert_eq!(y.receiving_nonce(), u64::MAX);
                y.set_receiving_nonce(k);
            }
            assert_eq!(y.read_message(&m[..n], &mut out).unwrap(), 5);
        }
    }
    let keys = logs.iter().zip(start).flat_map(|(l, n)| l.lock().unwrap()[n..].iter().map(|u| (u.key, u.nonce)).collect::<Vec<_>>()).collect();
    (Shown { messages, hash, keys }, failed)
}

fn main() {
    for (name, short, dh, psk) in [("pin", pin::short_buffer(), pin::failing_dh(), pin::late_psk()), ("main b202ffc", head::short_buffer(), head::failing_dh(), head::late_psk())] {
        println!("F1 at {name}: one key and nonce used twice after a short buffer {short:?}, a failing DH {dh:?}, a late psk {psk:?} (true: for the same text)");
        assert!([&short, &dh, &psk].iter().all(|x| x.0 == [true] && x.1), "one reuse each, for the same text, and the other party accepts the message");
    }
    let old = old::short_buffer();
    println!("GHSA-hxgq-9wwm-g797 on 0.10.0: {old:?} (false: for two different texts)");
    assert!(old.0.contains(&false), "0.10.0 uses one key and nonce for two texts");
    let (clean, none) = session(false);
    let (faulty, n) = session(true);
    assert_eq!(none, 0);
    assert_eq!(clean, faulty, "a refused call left something behind");
    println!("a session with {n} refused calls in the handshake, and more after it, is the same as one without");
}
