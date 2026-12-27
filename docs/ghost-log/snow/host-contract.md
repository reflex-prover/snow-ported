# snow: host contract

What the port leaves to others. The octets from the peer, the application's choices, the order of its calls and all arguments are arbitrary unless
a row says otherwise.

| Provider | Contract | Checked by |
|---|---|---|
| The peer | Nothing | |
| The resolver (`CryptoResolver` in [resolvers/mod.rs](../../../src/ports/snow/resolvers/mod.rs)) | For each choice, every object it gives computes the same functions and has the same name, with the lengths of §4 (`dh_ok`, `hash_ok`, `cipher_ok`); whether it has one does not change between calls. Its objects have the `source` that it names, and write in its ledger. It says which generators, key pairs and ciphers are as it gives them (`fresh_rng`, `fresh_dh`, `fresh_cipher`) | `scripts/snow/diff.sh`, `mod contract`, for snow's default resolver and its ring resolver: one new object is as another |
| `Dh` | `set` takes a private key and gives its public key; `generate` asks the generator once, for the private key, and takes what it gives; it fails with `Rng` if that fails, and the pair is then as it was; `dh` is a function of the private and the public key and fails with `Dh`. A pair's public key is `public(private)`. At most 56 octets for a key and for an output | `mod contract` |
| `Cipher` | `encrypt` and `decrypt` are functions of the key, nonce, additional data and text. A ciphertext is 16 octets longer than its text; what `decrypt` accepts is that long too. `encrypt` writes no more than the ciphertext, and `decrypt` no more than the length of the ciphertext, also when it refuses; what `decrypt` leaves there is a function of its arguments and of what was there (`left`). `encrypt` and `rekey` are written in the ledger | `mod contract` |
| `Hash` | `result` is a function of the input since `reset`. After `result`, `hmac` and `hkdf` the object has nothing or its last input: for the last two, the input of the last of the hashes they are made of. 32 to 64 octets of output, blocks of 64 to 128 | `mod contract` |
| `Random` | None on the values. Each use is written in the ledger, with the octets or that it failed. An ephemeral key is recorded as drawn, not as fresh | |
| The application: stateless mode | It does not give one nonce twice for sending under one key. Otherwise clause 1 does not hold for that key, as `careless` says | §14: "Reusing a nonce value for n with the same key k for encryption would be catastrophic" |
| The application: its own keys | It does not install one key twice, nor one that the session derived | the same |
| The application: the session | It uses it only by the functions that upstream exports. In the port the fields and the inner functions are public too, so that the specifications can name them | in upstream, the compiler |
| The application: `payload` | At most `isize::MAX` octets, as every Rust slice | the language |
| Every function of the host | It returns. The resolver's objects have no functions but those stated in `hosts.rs`, or the port does not use them | the first: not checked; the second: `scripts/snow/surface.py` |
| Allocation | Succeeds | |

**The host keeps the ledger.** `Cipher::encrypt`, `Cipher::rekey`, `Dh::generate` and `Random::try_fill_bytes` are handed the ledger of the session
([ledger.rs](../../../src/protocol/Noise/ledger.rs)), a ghost, and write in it what they did. To write there takes a licence, which is made with the ledger and which the
host has; so no part of the port can write in it, or use these functions and leave no trace. The theorem asks for a new ledger, and says at the end that it
holds the draws and the encryptions of the log, in their order, and nothing else.

**The contract can be met.** [hosts.rs](../../../src/ports/snow/hosts.rs) states every trait a second time, with adapters in both
directions, so neither statement can ask or promise more than the other. It also has a host with trivial functions, for which the first message of the pattern NN is built and written.

A resolver whose functions are weak, or all constant, keeps this contract. Nothing here says that a key is hard to guess, or that two keys of a session differ. Clause 1 for the octets of
the keys needs the second ([spec.md](spec.md#assumptions-and-omissions)).
