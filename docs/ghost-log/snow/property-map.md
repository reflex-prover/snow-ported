# snow: property map

Not reviewed by a person.

`theorem_exec_snow` in [exec_bridge.rs](../../../src/ports/snow/exec_bridge.rs) sets a session up as the application likes, builds it, and runs any list of
calls on it with any arguments. Its result is `told` for every run, and `safe` for every session that was built.

| # | Clause (the row's Property) | Source | Model | Conjunct for the port |
|---:|---|---|---|---|
| 1 | "No (key, nonce) pair is ever used for two AEAD encryptions" | Noise §14, §5.1, §11.4 | `no_reuse`, `counted_apart`, `reserved_kept` in `theorem_noise_safe` | For keys as derivations, not for their octets (below). `safe`: `clauses` in every state of the run, over all encryptions that went out (`seals_in(sent) == sealed`), which are all that the host's cipher made (`ledger@ == deeds(c, log)`) |
| 2 | "handshake tokens are processed in pattern order with split exactly at the end" | Noise §5.3, §7.1 | `in_order` in `theorem_noise_safe` | `safe`: `clauses` in every state; `told`: each message written has the octets of the pattern's tokens, and each read is taken apart by them; `handshake_holds` in `contracts.rs`: the object has the transport keys exactly when all messages are done |
| 3 | "a call that returns an error leaves the HandshakeState unchanged (snow's own API contract)" | snow (`Checkpoint`), GHSA-hxgq-9wwm-g797 | `advance` of a refused call | `told`: `op_at`, for every operation of the run, those of the transport phase included; and `unchanged`, field by field, in the contracts of `write_message` and `read_message` |

**Clause 1 has one condition, on names of keys too.** Two things are in the application's hands: the nonces it gives in the stateless mode, and the keys it installs itself.
`no_reuse` holds as long as it does not give one nonce twice for sending under one key, and does not install one key twice (`!careless`). Where
snow counts, no condition is needed: `counted_apart` holds whatever the application does, and leaves out only Rekey() of a key that was installed twice.
snow cannot rule either case out; it does not keep the nonces or the keys.

**Clause 1 is proved for names of keys**, each one the derivation of the key ([spec](spec.md)). Two uses with the same key octets and the same nonce would have
different derivations (`octets_apart`). That there are no such uses is not proved. It needs two assumptions: HKDF and REKEY() give different keys for different derivations, and the
application installs no key that the session derives ([spec.md](spec.md#assumptions-and-omissions)).

**Clause 3 has one exception.** `into_transport_mode` and `into_stateless_transport_mode` take the handshake by value. When they fail there is no HandshakeState
any more; `told` says that the session is gone.

**`source: code`:** which error stands for which reason, and the choices that [spec.md](spec.md) lists under this mark.

`told` also says:
- the session has the setup that was asked for, or it was not built for a reason that holds; if the builder refused one of the application's choices, the error is
  the one for the first that it refused;
- every operation was run once, in its order, and nothing else was;
- each reply is the one that the model gives, octet for octet;
- each ephemeral key drawn is what the generator of the resolver gave when it was asked for it (`safe`, by the ledger). It is asked once for each, and for nothing else;
- the functions that only read, asked after every call, show the state: turn, end of the handshake, the other party's static key, the handshake
  hash, both counts.

Beside the theorem, `contracts.rs` says for each function that upstream exports: what it changes in the object, with every field named, and in the host's objects in it; what it leaves in the
buffer; and that a conversion to the transport phase succeeds only after the last message. Every call returns: Verus asks for it, and `scripts/snow/surface.py` fails
where it was told not to. The same script fails for a function, a type, a field or a constant in `src/ports/snow` that no list or second statement has ([gate.md](gate.md)).

## Shape

| Question | Answer | Reason |
|---|---|---|
| Do several nodes take part in the claim? | no | Every clause speaks of the keys, tokens and state of one party. The peer's messages are arbitrary octets |
| Do calls interleave on shared state? | no | Every call that changes the state takes `&mut self` and does not wait inside. `StatelessTransportState` takes `&self` and changes nothing |
| Is state kept across a restart? | no | snow stores nothing; a session that is dropped is over |
