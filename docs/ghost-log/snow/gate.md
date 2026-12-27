# snow: gate

Run from a reflex checkout with this repository mounted at `cases/snow-ported`. Each script exits 0 when it passes.

| Script | What it checks | Log in `evidence/` |
|---|---|---|
| `scripts/snow/check.sh` | No forbidden attribute; ghost logs and histories created only where `surface/ghost-sites.txt` says; the calls in `surface/top.txt` are made; Verus on the whole case; `surface.py` (below); step contracts, StateMatch, ghost fields and I/O boundary; the trusted manifest is empty; `audit-surface.md` is current; the pattern table is the specification's | `check.log` |
| `scripts/snow/negative_controls.py --evidence FILE` | Each named wrong version (`controls.py`) is rejected with the error it names, by Verus or by `surface.py` | `negative-controls.txt` |
| `scripts/snow/diff.sh` | The port and unmodified upstream agree on 30,000 random sessions of two parties: every reply, everything the reading functions show after every call, every encryption, and every other call that changes an object of the host; the two resolvers of snow keep the host contract, as far as it can be tested. All on a stack of half a megabyte | `diff.log` |
| `scripts/snow/port_diff.sh` | Each item that differs from upstream carries a tag and has a row in `port-audit.md` | `port_diff.log` |
| `scripts/snow/recovery.sh` | Upstream behaves on its error paths as `recovery-paths.md` and `findings.md` say | `recovery.log` |
| `scripts/ci_local.sh lint` (reflex) | Reflex's own lints, with this case mounted | `ci_lint.log` |

**Verus alone is not the check.** It says that the functions keep their contracts, and that the second statements (`contracts.rs`, `published.rs`, `hosts.rs`) follow from
these. What is in the port and named nowhere there, it does not report. `scripts/snow/surface.py`, which `check.sh` runs on what Verus read, does.

**What it takes for the port.** All files of `src/ports/snow` but five: `contracts.rs`, `published.rs` and `hosts.rs` (the second statements, and the host that the claim
runs), `drive.rs` and `exec_bridge.rs` (the application that the claim runs). `read_proof.rs`, `transport_proof.rs` and `write_proof.rs` are proofs of the port.

In every file of `src/ports/snow`, of the port or not, it fails for:
- a function that is not in `surface/functions.txt`, or two of one name; any function that is compiled in a file of proofs;
- a type, a field, a variant, a trait or a constant that is not in `surface/types.txt` as it is there;
- a function or a loop for which Verus was told not to ask for an end;
- something that Verus takes on trust: a function without a body or with one that Verus does not read, the words `assume`, `admit`, `axiom` and `uninterp`, a contract for a function of another crate;
- code outside `verus! { }`, a `static`, a macro of its own, `unsafe`, or an attribute such as `cfg`, with which Verus would read other code than is compiled; a block comment or a raw
  string, which the script does not read.

In the port alone, it fails for:
- a function that upstream exports and `contracts.rs` does not call;
- a function of the host's traits that `hosts.rs` does not state;
- a call out of the port that is not in `surface/calls.txt`; a call to one of the five files, or the name of one;
- an array, or a function that takes memory from the heap, that is not in `surface/memory.txt`, or a function that calls itself.

In the rest of `src` it fails for a function that is compiled, something taken on trust, a file that is neither in `src/ports/snow` nor in `src/protocol/Noise` nor the harness, code of Verus in the
harness, and a module taken from any file but those of ReFlex's framework.

**What it does not look at:** what the five files call and what memory they use. And it compares lists: that something new is there it says, not what it does.
`port_diff.py` does not compare the five either, and fails for anything compiled in the three files of proofs ([port-audit.md](port-audit.md)).

The trusted manifest of the port has 0 items, as that of the specification: there is no `external_body`, `assume` or axiom of the case's own. The lint does look: on a copy with one
`external_body` and one `assume` put in, it reports both. It reads line by line and
does not find an `assume` with a space behind it; `surface.py` does, and asks what Verus read for functions whose body it did not check.

`diff.sh` allows one difference, F1's: for a message that is refused, upstream may have encrypted the static key, and the port must have encrypted nothing. It counts how often it met it.
