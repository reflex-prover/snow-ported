// Drive the Verus-compiled port and the pinned upstream crate side by side, on the same random sessions.
//
// Two parties of upstream talk to each other, with messages lost, altered and retried, buffers too small, keys missing, a generator
// that fails and a DH that refuses some keys. Each party's calls are then made on the port, through the function that the claim is
// about. Compared: what the builder says, every reply, what every reading function returns after every call, and every encryption, its
// key, nonce, additional data and text; and every call that changes one of the host's objects, in its order, with what it was given: so
// the objects hold the same after a session, too. The one difference allowed is fix F1's: a message that is refused encrypts nothing in
// the port. How often that is met is counted.
mod host;
use host::{Host, Log, Use, Work};
use port::builder;
use port::drive::{Choice, Op, Outcome, Reply, Seen, Told};
use port::error::{Error, InitStage, PatternProblem, Prerequisite, StateProblem};
use port::params::patterns::{HandshakeChoice, HandshakeModifier, HandshakeModifierList, HandshakePattern as Pat};
use port::params::{BaseChoice, CipherChoice, DHChoice, HashChoice, NoiseParams};
use snow_port::ports::snow as port;
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: u64) -> u64 { (self.next() >> 33) % n }
    fn one_in(&mut self, n: u64) -> bool { self.below(n) == 0 }
    fn bytes(&mut self, n: usize) -> Vec<u8> { (0..n).map(|_| self.next() as u8).collect() }
}

macro_rules! patterns { ($($n:ident)*) => { [$((stringify!($n), || Pat::$n)),*] } }
const PATTERNS: [(&str, fn() -> Pat); 38] = patterns!(N X K NN NK NX XN XK XX KN KK KX IN IK IX NK1 NX1 X1N X1K XK1 X1K1 X1X XX1 X1X1 K1N K1K KK1 K1K1 K1X KX1 K1X1
    I1N I1K IK1 I1K1 I1X IX1 I1X1);

/// The protocol: upstream reads it from its name, the port is given its parts.
struct Protocol { pattern: usize, psks: Vec<u8>, dh: usize, cipher: usize, hash: usize }
impl Protocol {
    fn name(&self) -> String {
        let psks: Vec<String> = self.psks.iter().map(|n| if *n == 99 { "fallback".into() } else { format!("psk{n}") }).collect();
        format!("Noise_{}{}_{}_{}_{}", PATTERNS[self.pattern].0, psks.join("+"), ["25519", "448"][self.dh], ["ChaChaPoly", "AESGCM", "XChaChaPoly"][self.cipher],
            ["SHA256", "SHA512", "BLAKE2s", "BLAKE2b", "BLAKE3"][self.hash])
    }
    fn params(&self) -> NoiseParams {
        let list = self.psks.iter().map(|n| if *n == 99 { HandshakeModifier::Fallback } else { HandshakeModifier::Psk(*n) }).collect();
        NoiseParams {
            name: self.name(),
            base: BaseChoice::Noise,
            handshake: HandshakeChoice { pattern: PATTERNS[self.pattern].1(), modifiers: HandshakeModifierList { list } },
            dh: [DHChoice::Curve25519, DHChoice::Curve448][self.dh],
            cipher: [CipherChoice::ChaChaPoly, CipherChoice::AESGCM, CipherChoice::XChaChaPoly][self.cipher],
            hash: [HashChoice::SHA256, HashChoice::SHA512, HashChoice::Blake2s, HashChoice::Blake2b, HashChoice::Blake3][self.hash],
        }
    }
}

// ---- upstream, call by call ----

fn error(e: snow::Error) -> Error {
    use snow::error::{Error as E, InitStage as I, PatternProblem as P, Prerequisite as Q, StateProblem as S};
    match e {
        E::Pattern(p) => Error::Pattern(match p {
            P::UnsupportedModifier => PatternProblem::UnsupportedModifier, P::InvalidPsk => PatternProblem::InvalidPsk, p => panic!("unexpected {p:?}"),
        }),
        E::Init(i) => Error::Init(match i {
            I::ValidateKeyLengths => InitStage::ValidateKeyLengths, I::ValidatePskLengths => InitStage::ValidatePskLengths,
            I::ValidateCipherTypes => InitStage::ValidateCipherTypes, I::GetRngImpl => InitStage::GetRngImpl, I::GetDhImpl => InitStage::GetDhImpl,
            I::GetCipherImpl => InitStage::GetCipherImpl, I::GetHashImpl => InitStage::GetHashImpl, I::ValidatePskPosition => InitStage::ValidatePskPosition,
            I::ParameterOverwrite => InitStage::ParameterOverwrite, i => panic!("unexpected {i:?}"),
        }),
        E::Prereq(Q::LocalPrivateKey) => Error::Prereq(Prerequisite::LocalPrivateKey),
        E::Prereq(Q::RemotePublicKey) => Error::Prereq(Prerequisite::RemotePublicKey),
        E::State(s) => Error::State(match s {
            S::MissingKeyMaterial => StateProblem::MissingKeyMaterial, S::MissingPsk => StateProblem::MissingPsk, S::NotTurnToWrite => StateProblem::NotTurnToWrite,
            S::NotTurnToRead => StateProblem::NotTurnToRead, S::HandshakeNotFinished => StateProblem::HandshakeNotFinished,
            S::HandshakeAlreadyFinished => StateProblem::HandshakeAlreadyFinished, S::OneWay => StateProblem::OneWay, S::Exhausted => StateProblem::Exhausted,
            s => panic!("unexpected {s:?}"),
        }),
        E::Input => Error::Input, E::Dh => Error::Dh, E::Decrypt => Error::Decrypt, E::Rng => Error::Rng,
        e => panic!("unexpected {e:?}"),
    }
}

fn word(e: &Error) -> &'static str {
    match e {
        Error::Pattern(PatternProblem::UnsupportedModifier) => "Pattern(UnsupportedModifier)", Error::Pattern(PatternProblem::InvalidPsk) => "Pattern(InvalidPsk)",
        Error::Pattern(_) => "Pattern(other)",
        Error::Init(InitStage::ValidateKeyLengths) => "Init(ValidateKeyLengths)", Error::Init(InitStage::ValidatePskLengths) => "Init(ValidatePskLengths)",
        Error::Init(InitStage::ValidateCipherTypes) => "Init(ValidateCipherTypes)", Error::Init(InitStage::GetRngImpl) => "Init(GetRngImpl)",
        Error::Init(InitStage::GetDhImpl) => "Init(GetDhImpl)", Error::Init(InitStage::GetCipherImpl) => "Init(GetCipherImpl)",
        Error::Init(InitStage::GetHashImpl) => "Init(GetHashImpl)", Error::Init(InitStage::ValidatePskPosition) => "Init(ValidatePskPosition)",
        Error::Init(InitStage::ParameterOverwrite) => "Init(ParameterOverwrite)",
        Error::Prereq(Prerequisite::LocalPrivateKey) => "Prereq(LocalPrivateKey)", Error::Prereq(Prerequisite::RemotePublicKey) => "Prereq(RemotePublicKey)",
        Error::State(s) => match s {
            StateProblem::MissingKeyMaterial => "State(MissingKeyMaterial)", StateProblem::MissingPsk => "State(MissingPsk)", StateProblem::NotTurnToWrite => "State(NotTurnToWrite)",
            StateProblem::NotTurnToRead => "State(NotTurnToRead)", StateProblem::HandshakeNotFinished => "State(HandshakeNotFinished)",
            StateProblem::HandshakeAlreadyFinished => "State(HandshakeAlreadyFinished)", StateProblem::OneWay => "State(OneWay)", StateProblem::Exhausted => "State(Exhausted)",
        },
        Error::Input => "Input", Error::Dh => "Dh", Error::Decrypt => "Decrypt", Error::Rng => "Rng",
    }
}

enum Up { Handshake(Box<snow::HandshakeState>), Transport(snow::TransportState), Stateless(snow::StatelessTransportState), Gone }

fn look(x: &Up) -> Seen {
    let key = |k: Option<&[u8]>| k.map(<[u8]>::to_vec);
    match x {
        Up::Handshake(h) => Seen::Handshake {
            initiator: h.is_initiator(), my_turn: h.is_my_turn(), finished: h.is_handshake_finished(), encrypted: h.was_write_payload_encrypted(),
            remote_static: key(h.get_remote_static()), hash: h.get_handshake_hash().to_vec(),
        },
        Up::Transport(t) => Seen::Transport { initiator: t.is_initiator(), remote_static: key(t.get_remote_static()), sending: t.sending_nonce(), receiving: t.receiving_nonce() },
        Up::Stateless(t) => Seen::Stateless { initiator: t.is_initiator(), remote_static: key(t.get_remote_static()) },
        Up::Gone => Seen::Gone,
    }
}

fn octets(r: Result<usize, snow::Error>, mut b: Vec<u8>) -> Reply {
    match r { Ok(n) => { b.truncate(n); Reply::Octets(b) }, Err(e) => Reply::Refused(error(e)) }
}

fn apply(x: Up, op: &Op) -> (Up, Reply) {
    match (x, op) {
        (Up::Handshake(mut h), Op::Write { payload, room }) => { let mut b = vec![0; *room]; let r = h.write_message(payload, &mut b); (Up::Handshake(h), octets(r, b)) },
        (Up::Handshake(mut h), Op::Read { message, room }) => { let mut b = vec![0; *room]; let r = h.read_message(message, &mut b); (Up::Handshake(h), octets(r, b)) },
        (Up::Handshake(mut h), Op::SetPsk { location, key }) => { let r = h.set_psk(*location, key); (Up::Handshake(h), match r { Ok(()) => Reply::Done, Err(e) => Reply::Refused(error(e)) }) },
        (Up::Handshake(h), Op::IntoTransport) => match h.into_transport_mode() { Ok(t) => (Up::Transport(t), Reply::Done), Err(e) => (Up::Gone, Reply::Refused(error(e))) },
        (Up::Handshake(h), Op::IntoStateless) => match h.into_stateless_transport_mode() { Ok(t) => (Up::Stateless(t), Reply::Done), Err(e) => (Up::Gone, Reply::Refused(error(e))) },
        (Up::Transport(mut t), op) => {
            let r = match op {
                Op::Send { ad, payload, room } => {
                    let mut b = vec![0; *room];
                    let r = match ad { Some(a) => t.write_message_with_additional_data(a, payload, &mut b), None => t.write_message(payload, &mut b) };
                    octets(r, b)
                },
                Op::Receive { ad, message, room } => {
                    let mut b = vec![0; *room];
                    let r = match ad { Some(a) => t.read_message_with_additional_data(a, message, &mut b), None => t.read_message(message, &mut b) };
                    octets(r, b)
                },
                Op::RekeyOutgoing => { t.rekey_outgoing(); Reply::Done },
                Op::RekeyIncoming => { t.rekey_incoming(); Reply::Done },
                Op::RekeyManually { initiator, responder } => { t.rekey_manually(initiator.as_ref(), responder.as_ref()); Reply::Done },
                Op::RekeyInitiatorManually(k) => { t.rekey_initiator_manually(k); Reply::Done },
                Op::RekeyResponderManually(k) => { t.rekey_responder_manually(k); Reply::Done },
                Op::SetReceivingNonce(n) => { t.set_receiving_nonce(*n); Reply::Done },
                _ => Reply::NoSuchCall,
            };
            (Up::Transport(t), r)
        },
        (Up::Stateless(mut t), op) => {
            let r = match op {
                Op::SendWith { nonce, ad, payload, room } => {
                    let mut b = vec![0; *room];
                    let r = match ad { Some(a) => t.write_message_with_additional_data(*nonce, a, payload, &mut b), None => t.write_message(*nonce, payload, &mut b) };
                    octets(r, b)
                },
                Op::ReceiveWith { nonce, ad, message, room } => {
                    let mut b = vec![0; *room];
                    let r = match ad { Some(a) => t.read_message_with_additional_data(*nonce, a, message, &mut b), None => t.read_message(*nonce, message, &mut b) };
                    octets(r, b)
                },
                Op::RekeyOutgoing => { t.rekey_outgoing(); Reply::Done },
                Op::RekeyIncoming => { t.rekey_incoming(); Reply::Done },
                Op::RekeyManually { initiator, responder } => { t.rekey_manually(initiator.as_ref(), responder.as_ref()); Reply::Done },
                Op::RekeyInitiatorManually(k) => { t.rekey_initiator_manually(k); Reply::Done },
                Op::RekeyResponderManually(k) => { t.rekey_responder_manually(k); Reply::Done },
                _ => Reply::NoSuchCall,
            };
            (Up::Stateless(t), r)
        },
        (x, _) => (x, Reply::NoSuchCall),
    }
}

fn same_reply(a: &Reply, b: &Reply) -> bool {
    match (a, b) {
        (Reply::NoSuchCall, Reply::NoSuchCall) | (Reply::Done, Reply::Done) => true,
        (Reply::Octets(a), Reply::Octets(b)) => a == b,
        (Reply::Refused(a), Reply::Refused(b)) => word(a) == word(b),
        _ => false,
    }
}
fn same_seen(a: &Seen, b: &Seen) -> bool {
    match (a, b) {
        (Seen::Handshake { initiator, my_turn, finished, encrypted, remote_static, hash },
            Seen::Handshake { initiator: i, my_turn: m, finished: f, encrypted: e, remote_static: r, hash: h }) => (initiator, my_turn, finished, encrypted, remote_static, hash) == (i, m, f, e, r, h),
        (Seen::Transport { initiator, remote_static, sending, receiving }, Seen::Transport { initiator: i, remote_static: r, sending: s, receiving: q }) => (initiator, remote_static, sending, receiving) == (i, r, s, q),
        (Seen::Stateless { initiator, remote_static }, Seen::Stateless { initiator: i, remote_static: r }) => (initiator, remote_static) == (i, r),
        (Seen::Gone, Seen::Gone) => true,
        _ => false,
    }
}
fn call_name(op: &Op) -> &'static str {
    match op {
        Op::Write { .. } => "write", Op::Read { .. } => "read", Op::SetPsk { .. } => "set_psk", Op::IntoTransport => "into transport", Op::IntoStateless => "into stateless",
        Op::Send { .. } => "send", Op::Receive { .. } => "receive", Op::SendWith { .. } => "stateless send", Op::ReceiveWith { .. } => "stateless receive",
        Op::RekeyOutgoing => "rekey outgoing", Op::RekeyIncoming => "rekey incoming", Op::RekeyManually { .. } => "rekey manually",
        Op::RekeyInitiatorManually(_) => "rekey initiator", Op::RekeyResponderManually(_) => "rekey responder", Op::SetReceivingNonce(_) => "set receiving nonce",
    }
}

// ---- a session ----

/// One party on upstream, with what it was asked and what it said.
struct Party { x: Up, host: Host, first: Seen, ops: Vec<Op>, told: Vec<Told>, cut: Vec<(usize, usize)>, start: usize, queue: Vec<(u64, Vec<u8>, Option<Vec<u8>>)>, nonce: u64 }
impl Party {
    fn call(&mut self, op: Op) -> Option<Vec<u8>> {
        let (x, reply) = apply(std::mem::replace(&mut self.x, Up::Gone), &op);
        self.x = x;
        let out = if let Reply::Octets(b) = &reply { Some(b.clone()) } else { None };
        self.told.push(Told { reply, seen: look(&self.x) });
        self.ops.push(op);
        self.cut.push((self.host.log.lock().unwrap().len(), self.host.work.lock().unwrap().len()));
        out
    }
}

type Stats = BTreeMap<String, u64>;
fn count(s: &mut Stats, k: impl Into<String>) { *s.entry(k.into()).or_default() += 1; }

/// The host builds the same session twice from these.
#[derive(Clone, Copy)]
enum Wish { Psk(u8, usize), Own(usize), Fixed(usize), Prologue(usize), Theirs(usize) }

fn alter(r: &mut Rng, mut m: Vec<u8>) -> Vec<u8> {
    match r.below(4) {
        0 => { let n = r.below(m.len() as u64 + 1) as usize; m.truncate(n); },
        1 => m.push(r.next() as u8),
        _ => if !m.is_empty() { let i = r.below(m.len() as u64) as usize; m[i] ^= 1 << r.below(8); },
    }
    m
}

fn session(seed: u64, stats: &mut Stats) {
    let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    r.next();
    let mut psks: Vec<u8> = Vec::new();
    if r.one_in(3) { for _ in 0..1 + r.below(2) { let n = if r.one_in(20) { r.below(12) as u8 } else { r.below(4) as u8 }; psks.push(n); } }
    if r.one_in(60) { psks.push(99); }
    let p = Protocol { pattern: r.below(38) as usize, psks, dh: r.one_in(60) as usize, cipher: r.below(3) as usize, hash: r.below(5) as usize };
    let Ok(params) = p.name().parse::<snow::params::NoiseParams>() else { count(stats, "names upstream does not parse"); return };

    // keys and other octets the application holds: 0 and 1 the static keys, 2 and 3 fixed ephemeral keys, then prologues, a wrong length
    let mut held: Vec<Vec<u8>> = (0..4).map(|_| r.bytes(32)).collect();
    held.push(b"prologue".to_vec());
    held.push(Vec::new());
    let odd = [0, 31, 33, 64][r.below(4) as usize];
    held.push(r.bytes(odd));
    let publics: Vec<Vec<u8>> = (0..2).map(|i| {
        let mut d = snow::resolvers::CryptoResolver::resolve_dh(&snow::resolvers::DefaultResolver, &snow::params::DHChoice::Curve25519).unwrap();
        d.set(&held[i]);
        d.pubkey().to_vec()
    }).collect();
    held.extend(publics);
    let keys: Vec<[u8; 32]> = (0..12).map(|_| r.bytes(32).try_into().unwrap()).collect();
    let fixed = r.one_in(12);
    let shared = (r.one_in(8), r.one_in(8), r.one_in(10), r.one_in(2));
    let ring = r.one_in(3);
    let mut parties: Vec<Party> = Vec::new();
    let mut wishes: Vec<Vec<Wish>> = Vec::new();
    for i in 0..2 {
        let log: Log = Arc::new(Mutex::new(Vec::new()));
        let host = Host { seed: r.next(), flaky: shared.0, picky: shared.1, lacks: if r.one_in(50) { 1 << r.below(4) } else { 0 }, ring, log, work: Work::default() };
        let mut w = Vec::new();
        if !r.one_in(25) { w.push(Wish::Own(if r.one_in(90) { 6 } else { i })); }
        if !r.one_in(12) { w.push(Wish::Theirs(if r.one_in(60) { 6 } else { 8 - i })); }
        for n in &p.psks { if *n < 10 && !r.one_in(8) { w.push(Wish::Psk(*n, *n as usize)); } }
        if fixed { w.push(Wish::Fixed(if r.one_in(20) { 6 } else { 2 + i })); }
        if shared.3 != r.one_in(25) { w.push(Wish::Prologue(if r.one_in(30) { 5 } else { 4 })); }
        if r.one_in(40) { w.push(Wish::Psk(r.below(14) as u8, 1)); }
        if r.one_in(40) && !w.is_empty() { let x = w[r.below(w.len() as u64) as usize]; w.push(x); }
        for a in (1..w.len()).rev() { w.swap(a, r.below(a as u64 + 1) as usize); }
        let built = (|| {
            let mut b = snow::Builder::with_resolver(params.clone(), Box::new(host.clone()));
            for x in &w {
                b = match *x {
                    Wish::Psk(n, k) => b.psk(n, &keys[k])?, Wish::Own(k) => b.local_private_key(&held[k])?, Wish::Fixed(k) => b.fixed_ephemeral_key_for_testing_only(&held[k]),
                    Wish::Prologue(k) => b.prologue(&held[k])?, Wish::Theirs(k) => b.remote_public_key(&held[k])?,
                };
            }
            if i == 0 { b.build_initiator() } else { b.build_responder() }
        })();
        match built {
            Ok(h) => {
                let x = Up::Handshake(Box::new(h));
                let start = host.work.lock().unwrap().len();
                parties.push(Party { first: look(&x), x, host, ops: vec![], told: vec![], cut: vec![], start, queue: vec![], nonce: 0 });
                wishes.push(w);
            },
            Err(e) => {
                let e = error(e);
                count(stats, format!("not built: {}", word(&e)));
                match port_run(&p, &w, &held, &keys, i == 0, Vec::new(), host) {
                    Outcome::NotBuilt(f) => assert_eq!(word(&e), word(&f), "seed {seed}: the builder's error"),
                    _ => panic!("seed {seed}: the port built what upstream refuses, {}", word(&e)),
                }
                return;
            },
        }
    }

    // ---- the conversation ----
    let stateless = r.one_in(3);
    let mut wire: [Option<Vec<u8>>; 2] = [None, None];
    for _ in 0..12 + r.below(30) {
        let turn = |x: &Up| matches!(x, Up::Handshake(h) if h.is_my_turn() && !h.is_handshake_finished());
        let i = if r.one_in(10) { r.below(2) as usize } else if wire[0].is_some() { 0 } else if wire[1].is_some() { 1 } else if turn(&parties[0].x) { 0 } else if turn(&parties[1].x) { 1 } else { r.below(2) as usize };
        let size = if r.one_in(60) { 65_400 + r.below(200) } else { r.below(40) } as usize;
        let room = |r: &mut Rng, need: usize| if r.one_in(9) { r.below(need as u64 + 1) as usize } else if r.one_in(9) { need } else { need + 200 };
        match &parties[i].x {
            Up::Handshake(h) if h.is_handshake_finished() && !r.one_in(12) => { parties[i].call(if stateless { Op::IntoStateless } else { Op::IntoTransport }); },
            Up::Handshake(_) if r.one_in(90) => { parties[i].call(if r.one_in(2) { Op::IntoStateless } else { Op::IntoTransport }); },
            Up::Handshake(_) if r.one_in(if shared.2 || !p.psks.is_empty() { 6 } else { 30 }) => {
                let n = if p.psks.is_empty() || r.one_in(6) { r.below(12) as usize } else { p.psks[r.below(p.psks.len() as u64) as usize] as usize };
                let key = if r.one_in(10) { r.bytes(31) } else { keys[if r.one_in(12) { 0 } else { n.min(11) }].to_vec() };
                parties[i].call(Op::SetPsk { location: n, key });
            },
            Up::Handshake(h) => {
                let writes = if r.one_in(15) { r.one_in(2) } else { h.is_my_turn() };
                if writes {
                    let payload = r.bytes(size);
                    let room = room(&mut r, size + 112);
                    if let Some(m) = parties[i].call(Op::Write { payload, room }) { wire[1 - i] = Some(m); }
                } else {
                    let m = match &wire[i] { Some(m) => m.clone(), None => { let n = r.below(120) as usize; r.bytes(n) } };
                    let message = if r.one_in(7) { alter(&mut r, m) } else { m };
                    let room = room(&mut r, message.len());
                    if parties[i].call(Op::Read { message, room }).is_some() || r.one_in(12) { wire[i] = None; }
                }
            },
            Up::Gone => { parties[i].call(Op::Write { payload: vec![], room: 100 }); },
            Up::Transport(_) | Up::Stateless(_) => {
                let is_stateless = matches!(parties[i].x, Up::Stateless(_));
                let ad = r.one_in(3).then(|| r.bytes(5));
                let given = ad.clone();
                let op = match r.below(24) {
                    0 => Some(Op::RekeyOutgoing),
                    1 => Some(Op::RekeyIncoming),
                    2 => Some(Op::RekeyManually { initiator: r.one_in(2).then(|| keys[r.below(3) as usize]), responder: r.one_in(2).then(|| keys[r.below(3) as usize]) }),
                    3 => Some(Op::RekeyInitiatorManually(keys[r.below(12) as usize])),
                    4 => Some(Op::RekeyResponderManually(keys[r.below(12) as usize])),
                    5 => Some(Op::SetReceivingNonce(if r.one_in(3) { u64::MAX - r.below(3) } else { r.below(5) })),
                    7 if parties[i].queue.is_empty() => {
                        let n = r.below(60) as usize;
                        let message = r.bytes(n);
                        Some(if is_stateless { Op::ReceiveWith { nonce: if r.one_in(2) { u64::MAX } else { r.below(9) }, ad: given, message, room: 100 } } else { Op::Receive { ad: given, message, room: 100 } })
                    },
                    6 => Some(if is_stateless { Op::Send { ad: None, payload: vec![], room: 16 } } else { Op::Write { payload: vec![], room: 16 } }),
                    _ => None,
                };
                if let Some(op) = op { parties[i].call(op); continue; }
                if parties[i].queue.is_empty() || r.one_in(3) {
                    let payload = r.bytes(size);
                    let room = room(&mut r, size + 16);
                    let nonce = if !is_stateless { 0 } else if r.one_in(15) { u64::MAX - r.below(2) } else if r.one_in(15) { r.below(4) } else { parties[i].nonce += 1; parties[i].nonce };
                    let a = ad.clone();
                    let m = parties[i].call(if is_stateless { Op::SendWith { nonce, ad, payload, room } } else { Op::Send { ad, payload, room } });
                    if let Some(m) = m { parties[1 - i].queue.push((nonce, m, a)); }
                } else {
                    let k = if r.one_in(9) { r.below(parties[i].queue.len() as u64) as usize } else { 0 };
                    let (nonce, m, ad) = parties[i].queue.remove(k);
                    let ad = if r.one_in(15) { None } else { ad };
                    let message = if r.one_in(9) { alter(&mut r, m) } else { m };
                    let room = room(&mut r, message.len());
                    parties[i].call(if is_stateless { Op::ReceiveWith { nonce, ad, message, room } } else { Op::Receive { ad, message, room } });
                }
            },
        }
    }

    // ---- the same calls on the port ----
    for (i, q) in parties.into_iter().enumerate() {
        let host = Host { log: Arc::new(Mutex::new(Vec::new())), work: Work::default(), ..q.host.clone() };
        for (op, t) in q.ops.iter().zip(&q.told) {
            count(stats, format!("{}: {}", call_name(op), match &t.reply { Reply::NoSuchCall => "no such call", Reply::Refused(e) => word(e), _ => "done" }));
        }
        let kinds: Vec<&'static str> = q.ops.iter().map(call_name).collect();
        let ours = host.log.clone();
        let work = host.work.clone();
        let Outcome::Ran { first, told } = port_run(&p, &wishes[i], &held, &keys, i == 0, q.ops, host) else { panic!("seed {seed}: the port did not build {}", p.name()) };
        assert!(same_seen(&first, &q.first), "seed {seed}: the session as it starts");
        assert_eq!(told.len(), q.told.len());
        // every encryption, but those of messages that upstream then refused (F1)
        let theirs = q.host.log.lock().unwrap().clone();
        let mut expected: Vec<Use> = Vec::new();
        let mut at = 0;
        for (n, (a, b)) in told.iter().zip(&q.told).enumerate() {
            assert!(same_reply(&a.reply, &b.reply), "seed {seed}, party {i}, call {n} ({}): replies differ", kinds[n]);
            assert!(same_seen(&a.seen, &b.seen), "seed {seed}, party {i}, call {n} ({}): what is seen differs", kinds[n]);
            let used = &theirs[at..q.cut[n].0];
            at = q.cut[n].0;
            if matches!(b.reply, Reply::Refused(_)) {
                assert!(used.is_empty() || kinds[n] == "write", "seed {seed}, party {i}, call {n} ({}): a refused call other than a message encrypted", kinds[n]);
                if !used.is_empty() { count(stats, "F1: upstream encrypted for a message it then refused"); }
            } else {
                expected.extend_from_slice(used);
            }
        }
        {
            // the calls that change the host's objects, call by call: `at` has the places where the port's record may be after each
            let (a, b) = (work.lock().unwrap(), q.host.work.lock().unwrap());
            assert!(a.len() >= q.start && a[..q.start] == b[..q.start], "seed {seed}, party {i}: the host's objects at the start");
            let (mut at, mut from) = (vec![q.start], q.start);
            for (n, t) in q.told.iter().enumerate() {
                let theirs = &b[from..q.cut[n].1];
                from = q.cut[n].1;
                let mut next: Vec<usize> = Vec::new();
                for p in at.iter().copied() {
                    let same = a[p..].iter().zip(theirs).take_while(|(x, y)| x == y).count();
                    if same == theirs.len() { next.push(p + same); }
                    if matches!(t.reply, Reply::Refused(_)) && kinds[n] == "write" { // F1: the port refuses it sooner
                        next.extend(p..=p + same);
                        // the last one puts the key back
                        next.extend((p..=p + same).filter(|q| a.get(*q).is_some_and(|x| x.0 == "set a cipher key" && Some(x) == theirs.last())).map(|q| q + 1));
                    }
                }
                next.sort();
                next.dedup();
                if next.is_empty() {
                    let same = |p: usize| a[p..].iter().zip(theirs).take_while(|(x, y)| x == y).count();
                    let k = at.iter().map(|p| same(*p)).max().unwrap();
                    let p = *at.iter().find(|p| same(**p) == k).unwrap();
                    let name = |v: &[(&'static str, u64)]| v.iter().skip(k).take(6).map(|x| x.0).collect::<Vec<_>>();
                    panic!("seed {seed}, party {i}, call {n} ({}, {}): of {} calls on the host's objects {k} are the same; then the port has {:?} and upstream {:?}",
                        kinds[n], if let Reply::Refused(e) = &t.reply { word(e) } else { "done" }, theirs.len(), name(&a[p..]), name(theirs));
                }
                at = next;
            }
            assert!(at.contains(&a.len()), "seed {seed}, party {i}: the port gave the host's objects more");
            *stats.entry("calls that change the host's objects".into()).or_default() += a.len() as u64;
        }
        let ours = ours.lock().unwrap();
        assert!(*ours == expected, "seed {seed}, party {i}: the encryptions differ");
        *stats.entry("encryptions".into()).or_default() += ours.len() as u64;
        // clause 1, on what was recorded: only the application's own keys and nonces can be used twice
        let careless = kinds.iter().any(|k| k.starts_with("rekey") && !k.ends_with("ing")) || kinds.contains(&"stateless send");
        let twice = |v: &[Use]| { let mut seen = HashMap::new(); v.iter().any(|u| seen.insert((u.key, u.nonce), ()).is_some()) };
        if !careless { assert!(!twice(&ours), "seed {seed}: the port used a key and nonce twice"); }
        if !careless && twice(&theirs) { count(stats, "F1: upstream used a key and nonce twice"); }
    }
    count(stats, "sessions run");
}

fn port_run(p: &Protocol, w: &[Wish], held: &[Vec<u8>], keys: &[[u8; 32]], initiator: bool, ops: Vec<Op>, host: Host) -> Outcome {
    let choices = w.iter().map(|x| match *x {
        Wish::Psk(n, k) => Choice::Psk(n, &keys[k]), Wish::Own(k) => Choice::LocalPrivateKey(&held[k]), Wish::Fixed(k) => Choice::FixedEphemeralKey(&held[k]),
        Wish::Prologue(k) => Choice::Prologue(&held[k]), Wish::Theirs(k) => Choice::RemotePublicKey(&held[k]),
    }).collect();
    port::exec_bridge::theorem_exec_snow(Box::new(host), p.params(), choices, initiator, ops, vstd::prelude::Tracked::assume_new()).1
}

/// The whole test runs on a stack of half a megabyte: a proof says nothing of the stack that the port needs.
fn main() {
    std::thread::Builder::new().stack_size(512 * 1024).spawn(run).unwrap().join().unwrap();
}

fn run() {
    let _ = builder::MAX_PSKS;
    let n: u64 = std::env::args().nth(1).map_or(30_000, |s| s.parse().unwrap());
    let from: u64 = std::env::args().nth(2).map_or(0, |s| s.parse().unwrap());
    let mut stats = Stats::new();
    contract::check(&mut stats);
    for seed in from..from + n { session(seed, &mut stats); }
    for (k, v) in &stats { println!("{v:9}  {k}"); }
    // the runs have to have been to these places
    if n >= 20_000 {
        for k in ["write: done", "write: Input", "write: Dh", "write: Rng", "write: State(MissingPsk)", "write: State(NotTurnToWrite)", "write: State(HandshakeAlreadyFinished)",
            "read: done", "read: Input", "read: Dh", "read: Decrypt", "read: State(MissingPsk)", "read: State(NotTurnToRead)", "read: State(HandshakeAlreadyFinished)",
            "set_psk: done", "set_psk: Input", "into transport: done", "into transport: State(HandshakeNotFinished)", "into stateless: done", "into stateless: State(HandshakeNotFinished)",
            "send: done", "send: Input", "send: State(OneWay)", "receive: done", "receive: Decrypt", "receive: State(OneWay)", "receive: State(Exhausted)",
            "stateless send: done", "stateless send: State(Exhausted)", "stateless receive: done", "stateless receive: Decrypt", "stateless receive: State(Exhausted)",
            "not built: Init(ParameterOverwrite)", "not built: Init(ValidatePskPosition)", "not built: Init(ValidateKeyLengths)", "not built: Prereq(LocalPrivateKey)",
            "not built: Prereq(RemotePublicKey)", "not built: Init(GetDhImpl)", "not built: Init(GetHashImpl)", "not built: Init(GetCipherImpl)", "not built: Init(GetRngImpl)",
            "F1: upstream encrypted for a message it then refused", "F1: upstream used a key and nonce twice"] {
            assert!(stats.contains_key(k), "no run came to: {k}");
        }
    }
    println!("no difference in {n} sessions");
}

/// The host contract (docs/ghost-log/snow/host-contract.md), on snow's own two resolvers.
mod contract {
    use super::{count, Rng, Stats};
    use snow::params::{CipherChoice as C, DHChoice, HashChoice as H};
    use snow::resolvers::{CryptoResolver, DefaultResolver, RingResolver};

    /// A generator that remembers what it was asked.
    struct Asked { r: Rng, fails: bool, gave: Vec<Vec<u8>> }
    impl snow::types::Random for Asked {
        fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), snow::Error> {
            dest.copy_from_slice(&self.r.bytes(dest.len()));
            self.gave.push(dest.to_vec());
            if self.fails { Err(snow::Error::Rng) } else { Ok(()) }
        }
    }

    fn a_block(h: &H) -> usize { DefaultResolver.resolve_hash(h).unwrap().block_len() }

    pub fn check(stats: &mut Stats) {
        let mut r = Rng(0xDECAF);
        let all: [(&str, Box<dyn CryptoResolver>); 2] = [("default", Box::new(DefaultResolver)), ("ring", Box::new(RingResolver))];
        for (name, x) in &all {
            for c in [C::ChaChaPoly, C::AESGCM, C::XChaChaPoly] {
                let (Some(mut a), Some(mut b)) = (x.resolve_cipher(&c), x.resolve_cipher(&c)) else { continue };
                for _ in 0..300 {
                    let key: [u8; 32] = r.bytes(32).try_into().unwrap();
                    let nonce = if r.one_in(4) { u64::MAX } else { r.next() };
                    let (n, m) = (r.below(300) as usize, r.below(40) as usize);
                    let (plain, ad) = (r.bytes(n), r.bytes(m));
                    a.set(&key);
                    b.set(&key);
                    let extra = r.below(20) as usize;
                    let (mut t, mut u) = (vec![7; n + 16 + extra], vec![9; n + 16]);
                    assert_eq!(a.encrypt(nonce, &ad, &plain, &mut t), n + 16, "{name}: the length of a ciphertext");
                    assert_eq!(b.encrypt(nonce, &ad, &plain, &mut u), n + 16);
                    assert_eq!(t[..n + 16], u[..], "{name}: ENCRYPT is a function");
                    assert!(t[n + 16..].iter().all(|x| *x == 7), "{name}: what is behind a ciphertext stays");
                    let before = r.bytes(n + 40);
                    let mut out = before[..n + r.below(40) as usize].to_vec();
                    let mut again = out.clone();
                    assert_eq!(b.decrypt(nonce, &ad, &u, &mut out).unwrap(), n, "{name}: the length of a plaintext");
                    assert_eq!(out[..n], plain[..]);
                    // what it leaves is a function of its arguments and of what was there: the other object leaves the same
                    a.decrypt(nonce, &ad, &u, &mut again).unwrap();
                    assert_eq!(out, again, "{name}: what DECRYPT leaves in the buffer");
                    out.fill(7);
                    b.decrypt(nonce, &ad, &u, &mut out).unwrap();
                    assert!(out.iter().skip(n + 16).all(|x| *x == 7), "{name}: what is behind the plaintext and a tag stays");
                    out.fill(7);
                    let i = r.below(u.len() as u64) as usize;
                    u[i] ^= 1;
                    assert!(matches!(b.decrypt(nonce, &ad, &u, &mut out), Err(snow::Error::Decrypt)), "{name}: a forgery");
                    assert!(out.iter().skip(n + 16).all(|x| *x == 7), "{name}: the same after a forgery");
                    let mut out = before[..n + r.below(40) as usize].to_vec();
                    let mut again = out.clone();
                    assert!(b.decrypt(nonce, &ad, &u, &mut out).is_err() && a.decrypt(nonce, &ad, &u, &mut again).is_err());
                    assert_eq!(out, again, "{name}: what a refused DECRYPT leaves in the buffer");
                    // REKEY, as the port computes it
                    let mut z = [0; 48];
                    a.encrypt(u64::MAX, &[], &[0; 32], &mut z);
                    a.rekey();
                    b.set(&z[..32].try_into().unwrap());
                    let (mut t, mut u) = (vec![0; n + 16], vec![0; n + 16]);
                    a.encrypt(1, &ad, &plain, &mut t);
                    b.encrypt(1, &ad, &plain, &mut u);
                    assert_eq!(t, u, "{name}: REKEY");
                }
                count(stats, "host contract: ciphers");
            }
            for c in [C::ChaChaPoly, C::AESGCM, C::XChaChaPoly] {
                let (Some(a), Some(b)) = (x.resolve_cipher(&c), x.resolve_cipher(&c)) else { continue };
                let (mut t, mut u) = ([0; 48], [0; 48]);
                a.encrypt(3, b"ad", &[5; 32], &mut t);
                b.encrypt(3, b"ad", &[5; 32], &mut u);
                assert_eq!(t, u, "{name}: one new cipher is as another");
            }
            for h in [H::SHA256, H::SHA512, H::Blake2s, H::Blake2b, H::Blake3] {
                let (Some(mut a), Some(mut b)) = (x.resolve_hash(&h), x.resolve_hash(&h)) else { continue };
                let n = a.hash_len();
                assert!((32..=64).contains(&n) && (64..=128).contains(&a.block_len()), "{name}: the lengths of a hash");
                for _ in 0..300 {
                    let (m, k) = (r.below(400) as usize, r.below(a.block_len() as u64 + 1) as usize);
                    let (data, key) = (r.bytes(m), r.bytes(k));
                    a.reset();
                    a.input(&data);
                    let cut = r.below(m as u64 + 1) as usize;
                    b.input(&key);
                    b.reset();
                    b.input(&data[..cut]);
                    b.input(&data[cut..]);
                    let (mut t, mut u) = (vec![7; n + 9], vec![7; n + 9]);
                    a.result(&mut t);
                    b.result(&mut u);
                    assert_eq!(t, u, "{name}: a digest depends on the input since the last reset, and on nothing else");
                    assert_eq!(t[n..], [7; 9], "{name}: what is behind the digest stays");
                    // what it still has: that input, or nothing
                    let more = r.bytes(9);
                    let digest = |parts: &[&[u8]]| { let mut y = x.resolve_hash(&h).unwrap(); parts.iter().for_each(|p| y.input(p)); let mut d = vec![0; n]; y.result(&mut d); d };
                    let has = |y: &mut Box<dyn snow::types::Hash>, input: &[&[u8]]| {
                        let mut d = vec![0; n];
                        y.input(&more);
                        y.result(&mut d);
                        assert!(d == digest(&[&more]) || d == digest(&[&input.concat(), &more]), "{name}: what a hash object still has");
                    };
                    has(&mut a, &[&data]);
                    let hmac = |key: &[u8], data: &[u8]| {
                        let pad = |with: u8| (0..a_block(&h)).map(|i| key.get(i).copied().unwrap_or(0) ^ with).collect::<Vec<u8>>();
                        let outer = [pad(0x5c), digest(&[&pad(0x36), data])].concat();
                        (digest(&[&outer]), outer)
                    };
                    let (temp, outer) = hmac(&key, &data);
                    let mut t = vec![0; n];
                    a.hmac(&key, &data, &mut t);
                    assert_eq!(t, temp, "{name}: HMAC");
                    has(&mut a, &[&outer]);
                    let one = hmac(&temp, &[1]).0;
                    let (two, second) = hmac(&temp, &[&one[..], &[2]].concat());
                    let (_, third) = hmac(&temp, &[&two[..], &[3]].concat());
                    for (outputs, outer) in [(2, second), (3, third)] {
                        let mut o = [[0u8; 64]; 3];
                        let [o1, o2, o3] = &mut o;
                        a.hkdf(&key, &data, outputs, o1, o2, o3);
                        has(&mut a, &[&outer]);
                    }
                    // HMAC and HKDF by the port's code over the same digest
                    let mut p = super::host::H(x.resolve_hash(&h).unwrap(), super::Work::default());
                    let (mut o, mut q) = ([[5u8; 70]; 3], [[5u8; 70]; 3]);
                    let ([o1, o2, o3], [q1, q2, q3]) = (&mut o, &mut q);
                    a.hkdf(&key, &data, 3, o1, o2, o3);
                    super::port::types::Hash::hkdf(&mut p, &key, &data, 3, q1, q2, q3);
                    assert_eq!(o, q, "{name}: HKDF");
                }
                count(stats, "host contract: hashes");
            }
            for d in [DHChoice::Curve25519, DHChoice::Curve448] {
                let (Some(mut a), Some(mut b)) = (x.resolve_dh(&d), x.resolve_dh(&d)) else { continue };
                let (n, m) = (a.pub_len(), a.dh_len());
                assert!(n <= 56 && m <= 56, "{name}: the lengths of a DH");
                assert!(a.privkey() == b.privkey() && a.pubkey() == b.pubkey(), "{name}: one new key pair object is as another");
                let mut rng = x.resolve_rng().unwrap();
                for i in 0..200 {
                    // it asks the generator once, for the private key
                    let mut asked = Asked { r: Rng(r.next()), fails: i % 5 == 0, gave: vec![] };
                    let before = (b.privkey().to_vec(), b.pubkey().to_vec());
                    match b.generate(&mut asked) {
                        Ok(()) => assert!(!asked.fails && asked.gave.len() == 1 && asked.gave[0] == b.privkey(), "{name}: a private key is what the generator gave"),
                        Err(e) => assert!(matches!(e, snow::Error::Rng) && asked.fails && asked.gave.len() == 1 && before == (b.privkey().to_vec(), b.pubkey().to_vec()), "{name}: the generator failed, and the pair stays"),
                    }
                    a.generate(&mut *rng).unwrap();
                    b.set(a.privkey());
                    assert!(a.pubkey() == b.pubkey() && a.pubkey().len() == n && a.privkey().len() == a.priv_len(), "{name}: a key pair");
                    let mut p = r.bytes(n);
                    let mut long = p.clone();
                    long.extend(r.bytes(24));
                    let (mut t, mut u) = (vec![7; m + 9], vec![7; m + 9]);
                    assert_eq!(a.dh(&p, &mut t).is_ok(), b.dh(&long, &mut u).is_ok());
                    assert_eq!(t[..m], u[..m], "{name}: DH is a function of the first DHLEN octets");
                    p = a.pubkey().to_vec();
                    b.generate(&mut *rng).unwrap();
                    a.dh(b.pubkey(), &mut t).unwrap();
                    b.dh(&p, &mut u).unwrap();
                    assert_eq!(t[..m], u[..m], "{name}: DH agrees");
                }
                count(stats, "host contract: DH functions");
            }
        }
    }
}
