# snow: handoff

**Finding F1 has not been reported upstream.** The files call it `F1: undisclosed` and leave out its description, witness and controls. They do not hide where it is: the port's fix shows that, and
so does the rule in `scripts/snow/diff.rs` that allows for it when the port runs against unmodified upstream. The owner of this repository decided on 2026-12-27 to publish the case in this state.

The specification has not been reviewed by a person.

## Claim

Verus accepts the port and rejects these 269 named controls, under the [host contract](docs/ghost-log/snow/host-contract.md).

The port is one party of a Noise session in snow at `0d4eb159`: the builder, the handshake, and both transport modes. For any choices of the application, any sequence of its
calls and any octets that arrive, the clauses of the [property map](docs/ghost-log/snow/property-map.md) hold, clause 1 for keys as derivations. None is marked `not proved`.

1. No two encryptions have the same nonce and a key of the same derivation, unless the application repeats one of its own: it installs one key twice, or gives one nonce twice for
   sending under one key in the stateless mode. **For the octets of the keys this is not proved.** It then takes two assumptions that the theorem does not make: HKDF and REKEY() give
   different keys for different derivations, and the application installs no key that the session derives.
2. The tokens are processed in the order of the pattern, and the two transport keys are there exactly at its end.
3. A call that is refused leaves the session as it was. This is snow's own contract: Noise asks that a handshake that failed be deleted.

- **Shape:** several nodes no, interleaving no, restart no. Every clause speaks of the keys, tokens and state of one party.
- **`source: code`:** which error stands for which reason; a static key of the other party that was given and is then replaced by the one that arrives; what the
  application's own keys do to the counts; what `was_write_payload_encrypted` says; the names of the modifiers that a pattern admits ([spec.md](docs/ghost-log/snow/spec.md#choices)).
- **Fixes in the port:** one, F1: undisclosed. The claim is about the port with this fix, not about upstream as it stands.
- **Trusted items:** none, in the port or in the specification.

## Assumptions and omissions

Those of [spec.md](docs/ghost-log/snow/spec.md#assumptions-and-omissions). The ones most likely to surprise:

- The two assumptions of clause 1 for octets, above. The host contract does not ask for the first: the trivial host in `hosts.rs` keeps the contract, and with its hash the handshake keys and the
  transport keys of a session are all the same octets.
- A message that failed may leave the ephemeral key that was drawn for it in the object. No later call reads it: the next attempt draws another.
- Nothing is said of secrecy or authenticity. The claim is about how the functions are used; a host whose cipher or hash is weak meets the contract.
- What the cipher and the generator did is the host's word: it writes it in a ledger that is a ghost.
- The application uses only the functions that upstream exports. In the port the fields are public, for the specifications; an application that writes one is not covered.
- Two sessions are not compared. That ephemeral keys are fresh is the host's part.
- The host parses the protocol name. The claim holds whether the name fits the parts or not.
- In the stateless mode the application gives the nonces. If it gives one twice, clause 1 does not hold for it, as the claim says.
- Every call returns, but how long it takes and how much memory it needs is not proved. `surface.py` looks at arrays, allocation and recursion by their text.
- `dangerously_get_raw_split`, `generate_keypair` and snow's two resolvers are not ported. `diff.sh` tests the host contract on these resolvers.

## Verus is not the whole check

`check.sh` also runs [surface.py](scripts/snow/surface.py), which fails for what no statement names. 29 of the controls are for it ([gate.md](docs/ghost-log/snow/gate.md)).
- **In every file of `src/ports/snow`:** a function, type, field or constant that is not listed, code that Verus does not read, and anything that Verus takes on trust. The three files of proofs may have no function that is compiled.
- **In the port only:** a call out of it that is not listed, an array or a use of the heap that is not listed, a function that calls itself.
- **Not the port** are five files of that directory: `contracts.rs`, `published.rs`, `hosts.rs`, `drive.rs` and `exec_bridge.rs`. They have the second statements, and the application and the host
  that the claim runs. What these call and what memory they use is not looked at. The port may not call them.

## Controls

`scripts/snow/negative_controls.py` changes a copy of the case and checks it. [controls.py](scripts/snow/controls.py) names the changes, and
[expected.json](scripts/snow/expected.json) has the errors that each has to give.

- 269 wrong versions are rejected: upstream's fixed bugs put back, a wrong step in each clause, records and effects that do not match, weaker definitions and contracts, a weaker
  model, `assert(false)` at the end of the theorems and of the functions, all 69 wrong ports of the reviews, and the
  two of the second check. 240 are rejected by Verus and 29 by `surface.py`. One change is there twice, once for each of them, so 268 are different.
- 4 private controls do the same for F1: 3 are rejected, and another fix is accepted. They are not in this repository.

## How far the specification was tested

Four reviews, each by a fresh agent, looked for wrong ports that Verus accepts. They wrote 17, 18, 14 and 20, and Verus had accepted 10, 10, 4 and 7. Every gap was closed
([spec changes](docs/ghost-log/snow/spec-changes.md)).

**No review came back empty.** The rule for this work is to stop after four, so expect that more gaps can be found. What closed the last seven has been checked only by the author of the case.
The last round found nothing that changes what is sent, a nonce, the order of the tokens or the state that a later call reads; the gaps were in objects that no later call reads, in memory, and in
code that Verus does not see.

**The second independent check** wrote two more wrong versions, against `6a3b7f3`, and both got past the whole of `check.sh`: `surface.py` did not look at functions in eight files of `src/ports/snow`.
That is closed, with some gaps of the same kind that the author found then ([spec changes](docs/ghost-log/snow/spec-changes.md#after-the-second-independent-check)). It was a gap of the gate: the port had no
such function, and no definition, contract or proof changed. What closed it has been checked only by the author.

## Findings

- F1: undisclosed. `diff.sh` allows for it and does not report how often it met it. A private run of the same comparison counts it.
- GHSA-hxgq-9wwm-g797 and GHSA-7g9j-g5jg-3vv3 are public and fixed in upstream before the pin. Putting them back is rejected ([findings](docs/ghost-log/snow/findings.md)).

## Decisions a reviewer may want to change

- F1 is treated as security-relevant, because upstream's `SECURITY.md` asks for private reports.
- Clause 3 follows snow where it goes beyond Noise. An application that deletes the session after an error, as Noise asks, is one of its runs.
- When several reasons to refuse a call hold, the model leaves open which one is given.
- The host is asked that `generate` asks the generator once and takes what it gives as the private key, that a hash object keeps no more than its last input, and that `decrypt` leaves in the
  buffer a function of its arguments. That is so for both of snow's resolvers.

## History

This repository begins with one squashed commit. The commits before it are not published, since the early ones describe F1. The documents name one of them, `6a3b7f3`, which the second independent
check looked at. Every check was run again on the squashed commit, and [evidence/](docs/ghost-log/snow/evidence/) has those runs.

## Not applicable from the control list

Nothing is stored, no message is sent by the port itself and no effect is owed, so there is no control for a send before a durable write, a resume past a durable prefix, or an effect redeemed
twice.

## License files

`src/ports/snow/LICENSE-APACHE` and `LICENSE-MIT`, copied from upstream.
