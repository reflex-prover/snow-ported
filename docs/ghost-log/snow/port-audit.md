# snow: port ledger

Source: [snow](https://github.com/mcginty/snow/tree/0d4eb159f2959aa2d574ae18bd8cd1cbd1f3f07a/src) at 0d4eb159 (after 0.10.3), under
Apache-2.0 OR MIT (the licenses are copied into the port). The port keeps upstream's files, types and functions.

`scripts/snow/port_diff.sh` reads both sides as tokens, removes from the port what Verus erases, and compares them item by item: functions,
declared trait methods, the first lines of traits, types, type aliases and constants. It fails on a difference that has no tag in the code or
no row here, on a row for no difference, and on a file that it does not know. The five files that are not the port are named at the end. `--show` prints every difference. `scripts/snow/diff.sh` runs both sides on 30,000 random
sessions and compares every reply, everything the reading functions return after every call, and every encryption with its key.

## Read as the same

Before it compares, `port_diff.py` rewrites upstream's text by its table `READINGS`: the macros `message_vec!` and `static_slice!` expanded, so
the table of the 38 patterns is upstream's token for token. Visibility and attributes are not compared. The port makes public what upstream does not
([spec.md](spec.md#assumptions-and-omissions) says what this asks of the application), and it does not derive `Debug` and
`PartialEq`, nor `Clone` for `NoiseParams`, `HandshakeChoice` and `HandshakeModifierList`. On the port's side `let r = X; r` at the end of a
function, with a proof in between, is `X`.

## Kinds of change

| Tag | Change | Why the behavior is the same |
|---|---|---|
| T1 | The journal as an argument; `encrypt`, `rekey` and `generate` called through `journal.rs`; the ledger as an argument of the host's functions | The journal and the ledger are erased; the wrappers only make the call |
| T2 | `for` over a list as a loop with an index | The same elements in the same order, with the same early exits |
| T3 | A macro expanded: `copy_slices!`, `pattern_enum!` | The expansion |
| T4 | A form that Verus does not take, written another way: `?` on a `Result` as a `match`, `map` and `or_else` as `match`, `matches!` with a condition, `^=` on an element, `..=`, a literal slice as an array, `assert!` as a precondition, `unreachable!` as `unreached`, a parameter named `old`, `dyn CryptoResolver + Send` as a trait that asks for `Send` | The same steps |
| T5 | Private fields public, for the specifications; the value in a `Toggle` as `.inner` instead of by `Deref` | The same value |
| T6 | A method of `TryFrom`, `From`, `Into`, `Default` or `Checkpoint` as one of the type itself | Static dispatch either way |
| T7 | An arm of a message function, or its end, as a function of its own | The same steps, at the same place; an early return of the arm is an early return of the message |

## Fixes

| Fix | |
|---|---|
| F1 | `check_rest`: what can still go wrong with a message is found out before the static key in it is encrypted ([findings](findings.md)) |

## Changed items and items of the port alone

| Item | Tags | Note |
|---|---|---|
| `builder.rs: Builder::build` | T2, T4 | |
| `cipherstate.rs: CipherState::encrypt_ad`, `cipherstate.rs: CipherState::rekey` | T1 | |
| `cipherstate.rs: StatelessCipherState::encrypt_ad`, `cipherstate.rs: StatelessCipherState::rekey` | T1 | |
| `cipherstate.rs: StatelessCipherStates::from` | T6 | |
| `handshakestate.rs: HandshakeState::_read_message` | T2, T4, T5, T7 | |
| `handshakestate.rs: HandshakeState::_write_message` | T2, T4, T7 | |
| `handshakestate.rs: HandshakeState::check_rest` | F1 | The port's own. |
| `handshakestate.rs: HandshakeState::dh` | T5 | |
| `handshakestate.rs: HandshakeState::dh_len`, `handshakestate.rs: HandshakeState::pub_len` | T5 | |
| `handshakestate.rs: HandshakeState::get_remote_static` | T4, T5 | |
| `handshakestate.rs: HandshakeState::into_stateless_transport_mode`, `handshakestate.rs: HandshakeState::into_transport_mode` | T6 | |
| `handshakestate.rs: HandshakeState::new` | T2, T4, T5 | |
| `handshakestate.rs: HandshakeState::read_e` | T5, T7 | The arm of "e" in `_read_message`. |
| `handshakestate.rs: HandshakeState::read_s` | T4, T5, T7 | The arm of "s" in `_read_message`. |
| `handshakestate.rs: HandshakeState::write_e` | T1, T4, T5, T7 | The arm of "e" in `_write_message`. |
| `handshakestate.rs: HandshakeState::write_payload` | T1, T7 | What follows the loop in `_write_message`. |
| `handshakestate.rs: HandshakeState::write_s` | F1, T1, T5, T7 | The arm of "s" in `_write_message`, with the call of `check_rest`. |
| `journal.rs` | T1 | The port's own: the ghost journal, and the wrappers `encrypt`, `rekey` and `draw`. |
| `params/patterns.rs: HandshakePattern` | T3 | |
| `params/patterns.rs: HandshakeChoice::is_psk` | T2 | |
| `params/patterns.rs: HandshakeTokens::try_from` | T2, T4 | The table is upstream's. |
| `resolvers/mod.rs: BoxedCryptoResolver`, `resolvers/mod.rs: CryptoResolver` | T4 | `+ Send` of the box is a supertrait: every resolver is `Send`, not only one in the box. |
| `resolvers/mod.rs: FallbackResolver::resolve_cipher`, `resolvers/mod.rs: FallbackResolver::resolve_dh` | T4 | |
| `resolvers/mod.rs: FallbackResolver::resolve_hash`, `resolvers/mod.rs: FallbackResolver::resolve_rng` | T4 | |
| `stateless_transportstate.rs: StatelessTransportState::get_remote_static` | T4 | |
| `stateless_transportstate.rs: StatelessTransportState::new` | T6 | |
| `stateless_transportstate.rs: StatelessTransportState::read_message`, `stateless_transportstate.rs: StatelessTransportState::write_message` | T4 | |
| `stateless_transportstate.rs: StatelessTransportState::try_from` | T4 | |
| `symmetricstate.rs: SymmetricState::decrypt_and_mix_hash` | T3 | |
| `symmetricstate.rs: SymmetricState::encrypt_and_mix_hash` | T1, T3 | |
| `symmetricstate.rs: SymmetricState::initialize` | T3 | |
| `transportstate.rs: TransportState::get_remote_static` | T4 | |
| `transportstate.rs: TransportState::read_message`, `transportstate.rs: TransportState::write_message` | T4 | |
| `transportstate.rs: TransportState::try_from` | T4 | |
| `types.rs: Cipher::rekey` | T4 | The assertion on the length is proved. |
| `types.rs: Dh::dh_len` | T4 | No default: the host says it. Upstream's default is the length of a public key. |
| `types.rs: Hash::hkdf` | T3, T4 | |
| `types.rs: Hash::hmac` | T4 | The assertion on the length of the key is a precondition. |

## Not ported

| Item | | Why |
|---|---|---|
| `builder.rs: Builder::new` | not ported | Picks one of the host's resolvers and calls `with_resolver`. |
| `builder.rs: Builder::generate_keypair`, `builder.rs: Keypair`, `builder.rs: Keypair::eq` | not ported | A static key for the application, made outside any session. |
| `builder.rs: Builder::fmt`, `error.rs: Error::fmt`, `handshakestate.rs: HandshakeState::fmt` | not ported | Text for people. |
| `stateless_transportstate.rs: StatelessTransportState::fmt`, `transportstate.rs: TransportState::fmt` | not ported | Text for people. |
| `handshakestate.rs: HandshakeState::dangerously_get_raw_split` | not ported | Behind the feature `risky-raw-split`: it hands out the transport keys. |
| `params/mod.rs: BaseChoice::from_str`, `params/mod.rs: CipherChoice::from_str`, `params/mod.rs: DHChoice::from_str` | not ported | Parsing a protocol name: the host gives the parts. |
| `params/mod.rs: HashChoice::from_str`, `params/mod.rs: NoiseParams::from_str` | not ported | The same. |
| `params/patterns.rs: from_str`, `params/patterns.rs: HandshakeChoice::from_str`, `params/patterns.rs: HandshakeChoice::parse_pattern_and_modifier` | not ported | The same. |
| `params/patterns.rs: HandshakeModifier::from_str`, `params/patterns.rs: HandshakeModifierList::from_str` | not ported | The same. |
| `params/patterns.rs: SUPPORTED_HANDSHAKE_PATTERNS`, `params/patterns.rs: as_str`, `params/patterns.rs: HandshakeChoice::is_fallback` | not ported | No function of the component calls them. |
| `types.rs: Checkpoint`, `types.rs: Checkpoint::checkpoint`, `types.rs: Checkpoint::restore` | not ported | The trait; its implementations are ported as functions of the types (T6). |
| `utils.rs: Toggle::deref`, `utils.rs: Toggle::deref_mut` | not ported | T5. |

`lib.rs` only re-exports, and `resolvers/default.rs` and `resolvers/ring.rs` are the host's ([host contract](host-contract.md)).

## The application that the claim runs

Five files of `src/ports/snow` are not the port, and `port_diff.py` does not look at them. `drive.rs`, `exec_bridge.rs` and `contracts.rs` call the
ported functions, as an application would, with arbitrary arguments. `published.rs` has proofs and one function that is compiled, `theorem_stated`,
which states the top theorem again and calls it. `hosts.rs` has the host's traits a second time and a host with trivial functions. The port calls
nothing in them: `surface.py` fails if it does, and lists every function and type that they have ([gate](gate.md)).

`write_proof.rs`, `read_proof.rs` and `transport_proof.rs` have proofs of the port only. Both scripts fail if one of them has a function that is compiled.
