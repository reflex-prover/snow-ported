# snow: verification results

[theorem_exec_snow](../../../src/ports/snow/exec_bridge.rs) is an executable Verus theorem. Its arguments are a resolver, the parts of a protocol name, the
application's choices for the builder, the role, and a list of operations with their arguments. It builds the session, runs the operations on it
and returns the journal and everything the application was told.

It ensures `told`:
- if the session was not built, nothing is in the log, and the error names a reason that holds;
- if it was, its setup is the one that was asked for, and the log is the start of the session followed by the operations, all of them and in their order;
- each operation was one call of the model, or one for each key given to `rekey_manually`, and its reply is the model's answer: the octets of the
  message or of the payload, or a reason that holds;
- an operation that is refused leaves the state as it was (clause 3);
- after each operation the functions that only read show the state.

For a session that was built it also ensures `safe`:
- the log is a behavior of the [model](spec.md), and it is what crossed: every call, every ephemeral key drawn, every encryption and every answer;
- the host's ledger says the same: it drew these keys, from the resolver's generator, made these encryptions, and nothing else;
- clauses 1 and 2 hold in every state on the way: clause 1 for keys as derivations.

## What makes the statement mean what it says

- The keys in the log are derivations, from what the application gave, what was drawn and what arrived. They are not read from the port's fields. The port has
  to show that the octets it hands to the cipher are the octets of that derivation.
- What the cipher and the generator did is the host's word, not the port's: they write it in a ledger that the port cannot write in. An encryption or a draw
  that is not in the log, or one in the log that was not made, does not verify.
- [published.rs](../../../src/ports/snow/published.rs) spells out every definition of the port that the theorem is written with, so none can be weakened alone.
- [contracts.rs](../../../src/ports/snow/contracts.rs) states each public function's contract a second time and calls it. That is also where it stands what a call leaves in
  the buffers and what it changes in the object, what each field of the object is, and that a handshake has no transport keys before its end.
- [hosts.rs](../../../src/ports/snow/hosts.rs) states the host's traits a second time, and has a host that meets them.
- [surface.py](../../../scripts/snow/surface.py) fails for what these files do not name. In every file of `src/ports/snow`: a function, a type, a field, a variant or a constant
  that is new or another, a loop without a proof that it ends, code that Verus does not read. In the port, which is all of them but the three above, `drive.rs` and
  `exec_bridge.rs`: an exported function with no second statement, a new function of the host, a call or a use of memory that is not listed. [gate.md](gate.md) has the whole list.

## What it does not say

- That two keys which were derived in different ways have different octets. Clause 1 compares keys by their derivation. For octets it needs two assumptions that the theorem does not
  make: HKDF and REKEY() give different keys for different derivations, and the application installs no key that the session derives.
- That a key is secret, or a message authentic.
- Anything about two sessions together. That the ephemeral keys are fresh is the host's part.
- That the protocol name names the functions and the pattern that are used. The host parses it.

The full list is in [spec.md](spec.md), "Assumptions and omissions".

## Results

Run on 2026-12-27 with Verus 0.2026.12.20.7c69201. The logs are in [evidence/](evidence/). Everything ran on commit `SQUASHED` of this repository;
the next one adds the logs and this section.

- `check.sh`: 684 verified, 0 errors; no trusted items. `surface.py`: 163 functions of the port, 56 of them exported and each stated a second time; as many again in
  the five files that are not the port; 74 types and constants in all these files; 26 places of the port that use an array or the heap.
- `negative_controls.py`: 269 wrong versions rejected, each with the error it names: 240 by Verus and 29 by `surface.py`. They are 268 different changes: one is run by both. The 17 wrong
  ports of the first review, the 18 of the second, the 14 of the third, the 20 of the fourth and the two of the second independent check are among them. The controls of F1 (undisclosed) are kept outside this repository.
- `diff.sh`: the port and upstream agree on 30,000 random sessions, of which 19,388 were built. Each of the port's 8,262,782 calls that change an
  object of the host is one that upstream makes too, in the same order. The only difference it allows is F1 (undisclosed); how often it met it
  is not in the log.
- `port_diff.sh`: 149 items as upstream, 39 changed, 7 only in the port and 28 not ported; each change is tagged and audited.
- `recovery.sh` and reflex's `ci_local.sh lint`: passed.

No wrong port was written against this commit by anyone but the author of the case. The fourth review, which found gaps, was the last; the second independent check then wrote two against `6a3b7f3`,
and both got past the gate as it was ([spec changes](spec-changes.md#after-the-second-independent-check)).
