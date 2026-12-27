# snow: the specification

**Not reviewed by a person.**

The model is `src/protocol/Noise/`: one party of a Noise session, from its start to its last transport message. Its source is
[the Noise Protocol Framework, revision 34](https://noiseprotocol.org/noise.html) (2018-07-11); section numbers below are of that text.

| File | What it states | Source |
|---|---|---|
| `crypto.rs` | The DH, cipher and hash functions as parameters; HMAC, HKDF, REKEY's default | §4, §5.2; RFC 2104 |
| `pattern.rs` | Tokens, the 38 patterns, the psk modifiers | §7.1 to §7.6, §9.4, §18.1 |
| `schedule.rs` | What a key and the handshake hash are made of; their octets | §5.2 |
| `session.rs` | The party's state, the calls, and what each does | §5, §9.2, §11.3, §11.4 |
| `safety.rs` | The statements of clauses 1 and 2, and `theorem_noise_safe` | §14, §5.3 |
| `ledger.rs` | What the host writes down of its own doings: each use of the cipher and of the generator | |
| `walks.rs` | Lemmas on a message token by token | |

`scripts/snow/noise_patterns.py` compares the table of the patterns with the patterns as the text of the specification prints them.

## Keys are derivations

The state does not hold the cipher key or the chaining key. It holds what was mixed in, in order (`mixed`, `hashed`), and a key is named by how it was
derived (`Key`): the inputs of the chaining key so far; those inputs and a direction, for what Split() returns; Rekey() of a key; or a key
that the application chose. `key_octets` gives the octets of a named key by the HKDF of §4.3. Every use of ENCRYPT is one `Seal`: key, nonce,
additional data, text. `sealed` has all of them.
The setup also names the generator and the ledger of the session (`rng`, `ledger`). No step reads them; the theorem does.

So the model is the protocol's key schedule and transcript. It has no counterpart of snow's `CipherState`, `SymmetricState` or checkpoint.

## The calls

| Call | What it does | Refused when | Source |
|---|---|---|---|
| `Start` | Hashes the prologue and the keys of the pre-messages, the initiator's first | the application lacks one of these keys (`can_start`) | §5.3, §7.1 |
| `Write` | The tokens of the next message in order, then the payload. After the last message, Split() | not its turn; the handshake is over; a key or a psk of a token is missing; DH() fails; no ephemeral key can be drawn; the message is longer than the buffer or 65535 octets | §5.3, §3 |
| `Read` | The same for a message received | the same for reading; the message is too short; the static key or the payload does not authenticate, or does not fit the buffer | §5.3, §3 |
| `SetPsk` | Another pre-shared key for one place | its length or place is wrong | snow's API |
| `IntoTransport`, `IntoStateless` | The transport phase, with counters or without | the handshake is not over; the session is then gone | §5.3; §11.4 |
| `Send`, `Receive` | One transport message. In the stateless mode the application gives the nonce | the message is too long, does not fit, does not authenticate; the nonce is 2^64-1; the pattern is one-way and this is the wrong end | §5.1, §7.4, §11.4 |
| `RekeySending`, `RekeyReceiving` | Rekey(): one ENCRYPT with the nonce 2^64-1. The count goes on | never | §4.2, §11.3 |
| `Install` | The application's own key for one direction. The count goes on | never | snow's API |
| `SetReceivingNonce` | SetNonce() on the direction for receiving | never | §5.1, §11.4 |

**A refused call changes nothing** (`advance`): this is clause 3, and it is snow's contract, not the specification's (see below).

`can` is exact both ways: a call is refused only for a reason that holds, and it is refused when there is one. When several hold, the model leaves open
which one is given. Out of turn, after the last message, and at the wrong end of a one-way pattern there is no message of this party, so what would be wrong with one is
no reason; only the length of a message to read is one in any case, because snow looks at it first.

## What is proved of it

`theorem_noise_safe`, for every state of every run, for a pattern of the specification with any psk modifiers it admits:

- **`no_reuse`**: no two uses of ENCRYPT have the same key and the same nonce, unless the application was careless: it installed one key twice, or gave
  one nonce twice for sending under one key in the stateless mode.
- **`counted_apart`**: outside the stateless mode, even then, the only use that can repeat is Rekey() of a key that was installed twice.
- **`reserved_kept`**: the nonce 2^64-1 is used by Rekey() only (§5.1).
- **`in_order`**: the tokens processed (`trail`) are those of the first messages of the pattern, in order and none left out; the two transport keys exist
  exactly when all messages are done; and they are made of everything that was mixed in.

`octets_apart` ([exec_bridge.rs](../../../src/ports/snow/exec_bridge.rs)) is what `no_reuse` means for octets, written out: two uses of the cipher with the same key
octets and the same nonce would have keys of different derivations. It does not say that there are no such uses. That there are none needs the two assumptions that stand
[below](#assumptions-and-omissions) for clause 1 in octets.

## Choices

- **Clause 3 is snow's own contract, and it goes beyond Noise.** §5: "If any error is signaled by the DECRYPT() or DH() functions then the handshake
  has failed and the HandshakeState is deleted." snow keeps it instead, in the state before the call (`Checkpoint` in `types.rs`), so that the
  application can try again; its advisory GHSA-hxgq-9wwm-g797 treats a state that is not as before as a bug. The model lets the session go on after a
  refused call, and clauses 1 and 2 are proved with that. An application that ends the session, as Noise asks, is one of its runs.
  In the transport phase, Noise itself asks for it: "If an authentication failure occurs in DECRYPT() then n is not incremented" (§5.1).
- **An ephemeral key is drawn by the call that sends it.** A call that fails after the draw loses the key: the next attempt draws another. The key pair
  of the failed attempt stays in snow's object, where nothing reads it before it is replaced (`unchanged` and `stopped` in `handshakestate.rs` say so).
- **A PSK handshake mixes every "e" into the key** (§9.2), also when the psk token comes later. A pre-message is hashed only.
- **The psk that a token uses** is the one with the number of its modifier (§9.4); the specification leaves the choice to the application.
- **`source: code`.** The specification says nothing of these, and the model follows snow:
  - which error stands for which reason, and that a payload that does not fit the buffer is a `Decrypt` error;
  - a static key of the other party that the application gave is replaced by the one that arrives in the handshake;
  - what the application's own keys do to the counts (`Install`), and that `into_transport_mode` takes the session with it even when it fails;
  - `was_write_payload_encrypted` says whether there is a handshake key now;
  - the names of the modifiers a pattern admits: `psk0` up to the number of its messages, repeated ones included.

## What the claim says of a call beside its reply

- **It returns.** Verus asks each function and each loop of the port for a measure that decreases. There are attributes that switch this off; `surface.py` fails when
  one is used. That the host's functions return is assumed.
- **What it leaves in the buffer** (`contracts.rs`). After a read: the payload; where DECRYPT wrote, what it left there; behind that, what was there before. After an
  error, nothing new, but for one case: all but the payload was in order, there was room for it, and it did not authenticate. Then it may be what DECRYPT left. After a
  message that was to be written and is refused, the buffer may have the first tokens of it, up to the one that could not be written; out of turn, nothing new.
- **What it changes in the object** (`contracts.rs`), with every field named: a message that is written changes the transcript and its key, the turn, and the
  generator and the ephemeral key if one is drawn; one that is read, the other party's keys instead of these two; one of the transport phase, one count.
  What each field is, at any time, is in `handshake_holds`, `transport_holds` and `stateless_holds`.
- **What it leaves in the objects of the host** (`objects_after`, `objects_left` and `new_objects` in `contracts.rs`), also where no later call reads it. The hash object has the last
  input that the protocol gave it, or nothing. A cipher that has no key yet, and a key pair that was not given or drawn, are as the resolver gave them. After a refused message
  they are as some number of its tokens leaves them, with nothing against any of these: the hash object has the last input of the last of them; the ephemeral key pair and the handshake
  key are those of the message, if these tokens made them and there were none before. The claim does not say which number, only that it is zero out of turn: then nothing changes.

## Assumptions and omissions

Assumptions, all on the application, the resolver or the language ([host contract](host-contract.md)):

- The resolver's objects compute functions of their inputs, with the lengths of §4. The theorem assumes nothing of their strength. Clause 1 in octets does, as follows.
- A slice of octets is no longer than `isize::MAX`.
- The application uses a session only by the functions that upstream exports (`exported` in [functions.txt](../../../src/ports/snow/surface/functions.txt)). In upstream there is no other way: fields and inner functions are
  private. In the port they are public, so that the specifications can name them (T5 in [port-audit.md](port-audit.md)). An application that writes a field of the port itself is not one that the claim is about.

**Clause 1 in octets takes two assumptions more.** The theorem does not make them, and it does not say that they hold. It has clause 1 for keys as derivations (`no_reuse`). That
no two encryptions of a session have the same key octets and the same nonce follows from it only if also:

- **Different derivations give different keys.** No two keys of the session that were derived in different ways have the same 32 octets: not two outputs of HKDF, whether of one call
  or of two, nor what REKEY() makes of a key and any other key. This is an assumption on the hash function and the cipher. A resolver may keep the host contract and break it: with the
  trivial hash of the host in `hosts.rs`, every handshake key and both transport keys of a session are the same 32 octets.
- **The application installs no key that the session derives**, by HKDF or by REKEY(), also of a key that was installed before. That it installs no key twice, and gives no nonce twice
  for sending under one key in the stateless mode, is needed for the derivations already (`careless`).

Not said by the claim:

- **That two keys have different octets**, as just said.
- **That the keys are secret**, or that a message that authenticates comes from the peer. The claim is about how the functions are used.
- **Nonces across sessions.** Two sessions with one static key and the same ephemeral keys would derive the same keys. The draws are recorded; that they
  are fresh and random is the host's; that they come from the generator of the resolver, one use for each, is said. A fixed ephemeral key (`fixed_ephemeral_key_for_testing_only`) gives up exactly this.
- **Time and memory.** Every call returns, but how long it takes is not said, nor how often it computes a DH, a hash or DECRYPT, which are not in the
  ledger. How much memory it takes on the way is not said by a proof.
  `surface.py` looks at the text of the port, not at that of the application and the host that the claim runs ([gate.md](gate.md)): arrays have the lengths of [memory.txt](../../../src/ports/snow/surface/memory.txt), which are constants; only what builds a session takes memory from the heap; no function
  calls itself. An array that is put together of others would not be found. What a call leaves in memory that it gave back is not said, nor what the host's objects keep of their earlier inputs.
- **An encryption that the port would compute itself**, without the resolver's objects. The ledger has what the host's cipher did. The port has no cipher
  of its own; its hash is the host's too.
- **An all-zero DH output.** §12.1 allows an implementation to signal an error for it and discourages that; snow's default resolver does not.
- **The protocol name.** The host parses it; the claim holds for any name and any parts, whether they match or not.
- **Anything after a panic.** `unreached` and the array bounds are proved; allocation may fail.
- Hash functions have a block of 64 to 128 octets, which is what the four functions of §12 have.
- `dangerously_get_raw_split`, `generate_keypair`, the text forms, and the two resolvers that snow ships.
