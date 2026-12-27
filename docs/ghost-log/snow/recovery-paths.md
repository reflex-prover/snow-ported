# snow: recovery paths

Every arm of the component at 0d4eb159 that returns an error or restores a state (`snow/src/`), in groups. snow has no timeout, no retry of its own and nothing
that outlives the process. The application may call again after any error.

`scripts/snow/recovery.sh` runs these on unmodified upstream: a session in which 40 calls that must fail come between the others in the handshake, and more
after it, ends with the same messages, handshake hash and transport keys as the session without them. `scripts/snow/diff.sh` compares the
port with upstream on every such path, in random order.

| Group | Arms | Behavior on upstream | Judged by | In the port |
|---|---|---|---|---|
| R1 a message is not written: turn, end of the handshake | handshakestate.rs:220, 222 | Error, nothing changed | clause 3 | Same |
| R2 a message is not written: the ephemeral key | 230 (room), 234 (`Rng`) | Error, restored; the pair that was drawn stays in `e` | clause 3; `unchanged` | Same |
| R3 a message is not written: the static key | 247 (none), 251 (room), 256 (`Exhausted`) | Error, restored | clause 3 | Same. `Exhausted` cannot occur: the count is below 1000 |
| R4 a message is not written: what follows an encrypted static key | 263 (psk), 267 with 168, 170 (`Dh`), 276 (length), 279 | Error, restored, but the static key was encrypted | clauses 1 and 3 | F1: the same errors, before the encryption |
| R5 the state after a message that was not written | 204, 211-213, 475-486; symmetricstate.rs:175-184 | `rs`, `re`, `h`, `ck`, the cipher's key and nonce go back; `pattern_position` and `my_turn` had not changed yet | clause 3 | Same |
| R6 a message is not read: length, turn, end of the handshake | 313, 315, 317 | Error, nothing changed | clause 3 | Same |
| R7 a message is not read: too short for a key | 327, 340, 347 | Error, restored | clause 3 | Same |
| R8 a message is not read: a psk or a DH | 361, 365 with 168, 170 | Error, restored | clause 3 | Same |
| R9 a message is not read: it does not authenticate, or does not fit | 353, 371; symmetricstate.rs:139, 142; cipherstate.rs:59, 63, 66, 67 | Error, restored, with `rs` and `re` too. Too small a buffer is `Decrypt` as well | clause 3; `source: code` for the kind of error | Same |
| R10 the state after a message that was not read | 297, 304-306 | As R5 | clause 3 | Same |
| R11 a pre-shared key is refused | 388 | Error, the one that is there stays | clause 3 | Same |
| R12 the handshake is not over | transportstate.rs:27; stateless_transportstate.rs:27 | Error, and the session is gone: the function takes the object by value | clause 2; `source: code` | Same |
| R13 a transport message is not sent | transportstate.rs:79, 81; stateless_transportstate.rs:85, 87; cipherstate.rs:38, 40, 43, 134, 136, 139, 180 | Error, no nonce used | clauses 1 and 3 | Same |
| R14 a transport message is not received | transportstate.rs:126, 128; stateless_transportstate.rs:137, 139; cipherstate.rs:59, 66, 67, 152, 159, 180 | Error, no nonce used | clause 3 | Same |
| R15 the session cannot be built | builder.rs:110, 112, 127, 149, 162, 208, 212, 215-226, 229, 232, 235, 266; handshakestate.rs:72, 75, 92, 127; cipherstate.rs:97; params/patterns.rs:477, 479, 497 | Error, and there is no session | `told`: the error is one whose reason holds (`unfit`) | Same |

**Cannot be reached:** handshakestate.rs:89, 101, 113, 124 (`unreachable!`: a pre-message has no other token; proved); cipherstate.rs:63, 134, 156 in the transport
phase (Split() sets the key; proved); handshakestate.rs:72 and builder.rs:266 (the lengths were checked before, or are in the type).

**Out of scope:** the arms that parse a protocol name (params/mod.rs:34-184; params/patterns.rs:54, 169, 191-193, 241-250) and `generate_keypair` (builder.rs:176-180).
What the buffers of the application hold after an error (R2 to R4, R7 to R9) is in the contracts: `partly` for writing, `left_by_read` for reading, which says it exactly (spec.md).
