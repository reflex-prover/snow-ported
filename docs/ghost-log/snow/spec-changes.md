# snow: spec changes

Changes to the specification, the theorem or its views after the first proof, each with its reason.

| Change | Reason |
|---|---|
| `safe` says `seals_in(sent) == sealed` | The model's list of encryptions was tied to the log, but not to what went out |
| `op_at` says that a refused operation leaves the state as it was | Clause 3 was in the model (`advance`) and in the contracts of the port, but not in the theorem |
| `octets_apart` | Clause 1 speaks of named keys. This says what follows for the octets; it adds nothing to `no_reuse` |
| `HandshakeState::unchanged` in the contracts of `write_message`, `read_message` and `restore` | The model's state says nothing of the fields that it does not have |

## After the first review of wrong ports

A reviewer wrote 17 wrong ports, and Verus accepted 10 of them. They showed 7 things that the claim did not say. All 17 are now among the
[controls](../../../scripts/snow/controls.py), under "[review 1]", and all are rejected.

| Gap | The wrong ports that showed it | Change |
|---|---|---|
| 1. The port could encrypt without a record in the session's journal | The text encrypted a second time under its nonce, unrecorded; the same, recorded in a journal made for the purpose | The host keeps a ledger ([ledger.rs](../../../src/protocol/Noise/ledger.rs)) and writes every use of the cipher in it. Only the host's objects can write there. `safe` says that the session's ledger holds what the log says and nothing else. The pass, which the port could make itself, is gone |
| 2. A draw could be recorded that was not made | The generator failed, and a key of zeros was recorded as drawn; the ephemeral key was the number of the message | The ledger also has every use of the generator, with the octets it gave. `Dh::generate` asks it once, and the private key is what it gave |
| 3. Nothing said which generator is used | The builder threw the resolver's generator away; `FallbackResolver` took the one of the second resolver | Each object of the host has a `source`, and the resolver says which one it gives. The setup names the generator's (`Setup::rng`) and the ledger, so `told` ties both to the resolver that was given |
| 4. `unchanged` left out the generator | A message that was refused replaced the generator | `kept`, `unchanged` and the second statement `left_alone` say that it is the same one |
| 5. A pattern could be refused for a reason that does not hold | The two errors for modifiers were wrong | `problem` gives the reason: that of the first modifier that cannot be applied. `unfit` and the contracts of `try_from` and `apply_psk_modifier` name it |
| 6. The constructors `NoiseParams::new` and `FallbackResolver::new` had no second statement | `NoiseParams::new` dropped the modifiers, and its contract said so | Second statements in `contracts.rs` for both, and for the functions that read a pattern |
| 7. The transport keys were in the object before the handshake was over | Split() after every message | `splits`: until then neither of `cipherstates` has a key; and a message that is not the last leaves them as they are |

One omission was closed at the same time, though no wrong port used it: what a call leaves in the buffer beside its result
(`rest_kept`, `partly` and `left_by_read` in the port, `left_by_send` and `left_by_receive` in `contracts.rs`). The host contract of `Cipher` had to say it first.

`Setup` has two fields more, `rng` and `ledger`; no step of the model reads them. The host's contract asks more than before: the ledger, the `source` of
each object, that `generate` takes the private key from the generator as it is, and what a cipher leaves in the buffer. `scripts/snow/diff.sh` tests the last two on
snow's own resolvers; the ledger and the sources are ghosts, with nothing to test.

## After the second review of wrong ports

A second reviewer wrote 18 wrong ports, and Verus accepted 10. They showed 6 things that were not said. All 18 are among the controls, under "[review 2]", and all are
rejected: 16 by Verus, and two by `surface.py`, for what Verus has no statement for.

| Gap | The wrong ports that showed it | Change |
|---|---|---|
| 1. The two `try_from` that make a transport phase had no second statement | One took a handshake that was not over; one made every session the initiator's. Their contracts said so | Second statements in `contracts.rs` for both, and for the four `Error::from`. [surface.py](../../../scripts/snow/surface.py) fails when a function that upstream exports is not called there |
| 2. A field that was added to an object was not judged | Split() after every message, into a new field; a field that keeps every message that was refused | `contracts.rs` says what a call can change by naming it, and that all the rest of the object is equal (`wrote_only`, `read_only`, `left_alone`, and the same for the transport phase). `fields_fixed` and `parts_fixed` in `published.rs` do not verify with a field more |
| 3. The second statements listed the errors, modifiers and tokens that there are, not that there are no others | A modifier `Hfs` that has no effect; an error `Closed` for an empty message; an error for a psk that is not given yet | `errors_fixed`, `choices_fixed` and `run_types_fixed` in `published.rs`: there are no others; two errors do not stand for one reason; a session is not built for want of two things only, the static key and the other party's |
| 4. Nothing said that a call returns | A message that is too short was waited for, for ever, with the attribute that makes Verus accept it | `surface.py` fails when a function or a loop has such an attribute, in the form in which Verus reports it. The claim says it ([spec.md](spec.md)) |
| 5. The octets behind a payload could be anything | 16 octets behind a payload in clear were set to zero | The buffer after a read is said exactly. Where DECRYPT wrote, its content is a function of what it was given and of what was there (`left` in `crypto.rs`), and `left_by_read` and `left_by_receive` say which. So it can have nothing else, after an error too |
| 6. A function with a default body could be added to the host's traits | `Cipher::warm_up`, which is given the nonce and leaves no trace in the ledger | `surface.py` fails when a function of the host's five traits is not passed on by the adapters in `hosts.rs` |

The same reading showed more that no wrong port had used, and it was closed too:
- code outside `verus! { }`, for instance a `Drop`, which Verus passes over without a word; a `static`; `unsafe`; a `cfg`, with
  which a check can be missing from what is built; a call of a function outside the port that
  is not in [calls.txt](../../../src/ports/snow/surface/calls.txt); a function that the port has and [functions.txt](../../../src/ports/snow/surface/functions.txt) has not. All these are in `surface.py`;
- what is in the arrays of the object behind the hash, the chaining key and the keys of the other party: zeros (`clean`, and the exact arrays in `handshake_holds`);
- that reading leaves the generator and the ephemeral key alone, and writing the keys of the other party;
- that a transport object has the keys, the pattern and the role of the handshake that it was made of (`made_of`).

The model has one parameter more, `left`; no step reads it. The host is asked for one thing more: what its `decrypt` leaves in the buffer is a function of its
arguments and of what was there. `diff.sh` tests that on snow's own resolvers.

## After the third review of wrong ports

A third reviewer wrote 14 wrong ports, and Verus accepted four. All 14 are among the controls, under "[review 3]", and all are rejected, by Verus.

| Gap | The wrong port that showed it | Change |
|---|---|---|
| 1. That there is one base of a protocol name was not said | A new base `NoisePSK` is taken and has no effect: the pre-shared key is not mixed in | `choices_fixed` in `published.rs`: a base is `Noise`. And `surface.py` compares every type, trait and constant of the port, with its fields and variants, with [types.txt](../../../src/ports/snow/surface/types.txt), so that none can come without a name |
| 2. Nothing tied the parameters that the object keeps to those that were given | The object says that it uses Curve25519, ChaChaPoly and SHA256, whatever it uses | The contracts of `HandshakeState::new` and of both functions that build a session say that `params` is what was given. `handshake_holds` now goes through all fields of the object, and `transport_holds` and `stateless_holds` do the same for the two objects of the transport phase |
| 3. After a `Decrypt` error the buffer could have what DECRYPT leaves of the payload, whatever had failed | The payload is decrypted into the buffer after a static key that did not authenticate | That is so only if the payload was reached: this party's turn to read, a message that is not too long, all its tokens read with no error, a key, and room for the payload (`payload_due`, and `payload_reached` in `contracts.rs`). For a transport message in the same way: `receive_due` and `message_reached` |
| 4. After any error of `write_message` the buffer could have the first tokens of the next message | The ephemeral key is written into the buffer when it is not this party's turn | A refused message leaves the tokens before the one that cannot be written, and out of turn there is none (`Writing::writable`, and `can_be_sent` in `contracts.rs`). `contracts.rs` also says it in one line: out of turn, or after the last message, the buffer is as it was |

The same reading showed more that no wrong port had used. We wrote wrong ports for the first of these, and the contracts of the third review's commit accepted them:
- A call out of turn could be refused for what is wrong with the other party's message: for a payload that is too long, `Input` instead of `NotTurnToWrite`. In the
  same way the end of a one-way pattern that may not send could be told that its payload is too long. In the model (`no_write`, `no_read`, `no_send`, `no_receive`
  in `session.rs`) these reasons now hold only for the party whose message it is. The length of a message to read is one in any case, because snow looks at it first.
  The model allows less than before, and what it allows is what upstream does;
- the claim said that the builder refuses a choice with one of its two errors, not with which. It is the one for the first choice that is refused (`declined`);
- a message that is written and draws no key leaves the generator and the ephemeral key pair as they were (`same_others`, `wrote_only`);
- upstream asks that a resolver can be given to another thread (`Send`). `resolver_sendable` in `hosts.rs` compiles only while the port asks for it too. There is no
  control for this one: without `Send` the case does not compile.

## After the fourth review of wrong ports

A fourth reviewer wrote 20 wrong ports, and Verus accepted seven; `surface.py` refused two of these, so five got past the whole gate. None of them changed an octet that is sent, a
nonce, the order of the tokens or what a later call reads. All 20 are among the controls, under "[review 4]", and all are rejected: 18 by Verus and two by `surface.py`. This was the last
round. The second independent check wrote two more (below); nobody has written wrong ports against the case as it is now.

| Gap | The wrong ports that showed it | Change |
|---|---|---|
| 1. What the hash object was given last was not said. A comment only said that it is reset before each use | After Split(), or after every message, it is given the chaining key and keeps it; a text that was refused, also out of turn, is put into it after the state was restored | After every call it is said which input the object may still have, or that it is the object it was: the last MixHash() of the transcript; the last HMAC of Split(); after a refused message, the last input of one of its tokens, with nothing against any token up to there; out of turn, no change (`settled` and `stopped` in `handshakestate.rs`; `objects_after` and `objects_left` in `contracts.rs`) |
| 2. What is in a key object that the session does not use yet was not said | The static key is tried out in the object for the ephemeral key, and stays there | In a new session the generator, the three ciphers, and each of the two key pairs that the application did not give are as the resolver gave them (`fresh_rng`, `fresh_dh`, `fresh_cipher` of the resolver; `as_supplied` in `builder.rs`, `new_objects` in `contracts.rs`) |
| 3. The generator was tied to the resolver's by its source only | It is wrapped in a type of the port that keeps every private key it gave. `surface.py` refused it, Verus did not | The same: the generator is the object that the resolver gave |
| 4. Nothing was said of the memory that a call takes | A refused message is copied into an array of 64 megabytes on the stack | A proof cannot say it. `surface.py` compares every array of the port, and every function that takes memory from the heap, with [memory.txt](../../../src/ports/snow/surface/memory.txt), and fails for a function that calls itself. `diff.sh` runs its sessions on a stack of half a megabyte. [spec.md](spec.md) says what is still open |
| 5. None: `surface.py` refused it | The conversion of an error is moved out of `verus!` and gives false names | Kept as a control of `surface.py` |

The same reading showed more that no wrong port had used, and it was closed too:
- before there is a key, the cipher of the handshake was said to be unread, not what is in it. Now it is the one that it was; after a refused message that had come to a key, it has that key;
- the ephemeral key pair after a refused message is the one of that message, if it had come to its "e", and otherwise the one that was there. After a generator that failed too, which
  had to be asked of the host.

The host is asked for three things more: a hash object keeps after `result`, `hmac` and `hkdf` its last input or nothing; `generate` leaves the pair alone when it fails; and the resolver
says which objects are new. `diff.sh` tests the first two on snow's own resolvers, and that one new object is as another. It now also compares every call that changes one of the host's
objects with the one that upstream makes, in its order and with its arguments.

## After an independent check

No definition, contract or proof changed. The documents claimed clause 1 for keys, and `no_reuse` has it for their derivations. What the claim takes beside that to hold for octets was named in the
property map only, and in part. [spec.md](spec.md#assumptions-and-omissions) now has it among the assumptions: HKDF and REKEY() give different keys for different derivations, and the
application installs no key that the session derives. The other documents say the same.

## After the second independent check

No definition, contract or proof changed. This was a gap of the gate, and the port had nothing of what it let through. The check wrote two wrong versions, and both got past the whole of `check.sh`,
which the documents said could not happen. Both are controls now, under "[check 2]", and eleven more are beside them, one for each rule that is new. Verus accepts all thirteen, and so did `check.sh` as it was; `surface.py` refuses them now.

| Gap | What showed it | Change to `surface.py` |
|---|---|---|
| 1. The three files of proofs were not looked at, as if they were not the port | A function on `TransportState` in `transport_proof.rs` sets both nonces to 0. A function in `read_proof.rs` with an array of 64 megabytes is called for each refused message | They are the port, and may have no function that is compiled. `port_diff.py` fails for one too |
| 2. Nor were the five files of the application, the host and the second statements | The first function above does the same from any of them | Their functions and types are listed as well. The port may not call them or name them |
| 3. Nor was the rest of `src` | The same function beside the specification; code that Verus does not read, or a proof taken on trust, in a file beside the port or in the harness | No function that is compiled outside `src/ports/snow`; no file but those of the port, the specification and the framework; nothing of Verus in the harness |
| 4. Two functions of one name counted as one | A second `rekey` in an inner module of `journal.rs` sets both nonces to 0 | A name comes once |
| 5. A block comment was read as code | One that holds a `{` moves the end of `verus! { }` behind code that Verus does not read | There may be none |
| 6. The manifest of trusted items finds an `assume` only if its bracket follows at once | A proof of `false` in `read_proof.rs` by `assume (false)` | What Verus read is asked for each function whose body it did not check, and the text for the words that put something on trust, in every file |

The first two rows are the check's, the others the author's, found by looking for more of the same kind. `port_diff.py` had two such gaps: of the four `Error::from` it compared only the last, and it did
not compare type aliases and the first lines of traits, so that the move of `Send` from `BoxedCryptoResolver` to `CryptoResolver`, which was tagged, had no row in [port-audit.md](port-audit.md).

No change in this file admits more behavior, weakens a guard or drops an observed field.
