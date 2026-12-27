# snow: a Noise session

- **Implementation:** snow, commit `0d4eb159f2959aa2d574ae18bd8cd1cbd1f3f07a` (2026-12-20, after v0.10.3).
- **Component:** `HandshakeState::write_message` and `read_message` with checkpoint and restore, `SymmetricState`, `CipherState`,
  `TransportState`, `StatelessTransportState`, the builder and the pattern table.
- **Host:** the crypto functions behind `Box<dyn Cipher>`, `Box<dyn Dh>`, `Box<dyn Hash>` and `Box<dyn Random>`, the parser of the protocol name, and the
  caller. See the [host contract](host-contract.md).
- **Specification:** [spec.md](spec.md). Not reviewed by a person.
- **Claim:** [property-map.md](property-map.md), proved by `theorem_exec_snow`. In any session, whatever the application calls and whatever arrives: no
  two encryptions have the same nonce and a key of the same derivation, unless the application repeats a nonce or a key of its own; the tokens are processed
  in the pattern's order, with the two transport keys exactly at its end; and a refused call changes nothing. That no two encryptions have the same nonce and the
  same key octets follows only with two assumptions that the theorem does not make: HKDF and REKEY() give different keys for different derivations, and the
  application installs no key that the session derives ([spec.md](spec.md#assumptions-and-omissions)).
- **Results and checks:** [verification-summary.md](verification-summary.md), [gate.md](gate.md).
- **Findings:** [findings.md](findings.md). The port carries one fix, F1 (undisclosed).
- **Coupling, error paths, differences from upstream:** [coupling.md](coupling.md), [recovery-paths.md](recovery-paths.md), [port-audit.md](port-audit.md).
