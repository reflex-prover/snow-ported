# snow, ported for ReFlex

The snow case of [ReFlex](https://github.com/reflex-prover/reflex). It has three parts:
- a Verus port of the Noise state machine of
  [snow at 0d4eb159](https://github.com/mcginty/snow/tree/0d4eb159f2959aa2d574ae18bd8cd1cbd1f3f07a/src);
- a model of one party of a Noise session, from revision 34 of the specification;
- the proofs, scripts and evidence.

**What is verified.** For one party of a Noise session, whatever the application calls and whatever arrives:
- no two encryptions have the same nonce and a key of the same derivation, as long as the application does not repeat a nonce of its own (in the stateless
  mode) or install one key twice. That no two have the same nonce and the same key octets is not proved. It takes two assumptions more: HKDF and REKEY() give
  different keys for different derivations, and the application installs no key that the session derives
  ([assumptions](docs/ghost-log/snow/spec.md#assumptions-and-omissions));
- the tokens of the handshake are processed in the order of the pattern, and the two transport keys are there exactly at its end;
- a call that returns an error leaves the session as it was. This is snow's own contract, not the Noise specification's.

The port carries one fix, [F1](docs/ghost-log/snow/findings.md) (undisclosed), so this is a claim about the corrected port, not about upstream as it stands. The crypto
functions, the parser of protocol names and the application are the host's. Nothing is said about secrecy or authenticity. The specification has not been
reviewed by a person.

Start with the [case documentation](docs/ghost-log/snow/README.md).

## Verify

This repository is a submodule of reflex at `cases/snow-ported`. The proofs use ReFlex's framework
(`src/protocol/ghost_log_*.rs`) and its review tools from the reflex checkout around them, so run
everything from there. Use the latest stable Verus, installed as reflex's
[`docs/quickstart.md`](https://github.com/reflex-prover/reflex/blob/main/docs/quickstart.md) describes.

```bash
git clone --recurse-submodules https://github.com/reflex-prover/reflex
cd reflex
export VERUS_BIN=/path/to/verus
cases/snow-ported/scripts/snow/check.sh
cases/snow-ported/scripts/snow/diff.sh
cases/snow-ported/scripts/snow/recovery.sh
cases/snow-ported/scripts/snow/port_diff.sh
python3 cases/snow-ported/scripts/snow/negative_controls.py
```

Reflex's crate and CI do not include this case, so these scripts are its only checks. `check.sh` also runs
reflex's ghost-field and I/O-boundary lints on it.

## Licenses

ReFlex's code is under the [MIT license](LICENSE). The files under `src/ports/snow/` are adapted from
snow and stay under its licenses, Apache-2.0 or MIT
([`LICENSE-APACHE`](src/ports/snow/LICENSE-APACHE), [`LICENSE-MIT`](src/ports/snow/LICENSE-MIT)).
