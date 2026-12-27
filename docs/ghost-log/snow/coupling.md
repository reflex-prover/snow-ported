# snow: coupling

The session holds a ghost journal ([journal.rs](../../../src/ports/snow/journal.rs)): the log, what was received (the calls, with the ephemeral key drawn in
each) and what was sent (the encryptions and the answers); and it keeps the host's ledger. One call of the application is one segment of the log:

1. the call arrives (`begin`): one received entry, then one `Set` of the whole state after the call;
2. each encryption is recorded (`note`, inside `encrypt` and `rekey`), in the order the model gives, and then made, which the host writes in the ledger;
3. the answer is recorded and the segment is closed (`answer`).

`begin` needs `can`, so a call is recorded only once it is known how it ends. A handshake message is therefore recorded when its first encryption is
due, or at its end if it has none. By then nothing can go wrong any more: that is what fix F1 is for. An ephemeral key that was
drawn before stands in the ledger only (`waiting`) until the call is recorded.

| Obligation | Where it stands |
|---|---|
| StateMatch | `Party::state_match` in [drive.rs](../../../src/ports/snow/drive.rs), with the relation of each field in the comment. The phase is read off the object that the application holds; the rest stands in `stands` of the three objects |
| IOMatch | `Journal::io_ok`: what crossed is what the log says was received and sent. `host_did`: the ledger, which the host writes, has what the log says (`deeds`), and in a call what was drawn or is owed besides |
| LogLegal | `Journal::ready`; `begin` needs `can`, `note` needs the next encryption that the model gives the call |
| Growth | `Journal::did`: a call adds exactly one closed segment |
| Composition | `every_session` in [exec_bridge.rs](../../../src/ports/snow/exec_bridge.rs): `theorem_log_refines` on the log, then `theorem_noise_safe` on every state of the trace |

## The code against the state

| Code | Relation | Says |
|---|---|---|
| `CipherState`, `StatelessCipherState` | `holds` | Its key has the octets of the named key, and its nonce is the count |
| `SymmetricState` | `stands` | `h` is the digest of what was hashed, `ck` the chain of what was mixed, `has_key` says that something was mixed; the cipher holds the present handshake key; the rest of the arrays is zeros |
| `HandshakeState` | `mid`, `stands` | In a message, after any of its tokens; between messages |
| `write_message` | `writing` | After `i` tokens the text so far, the state and the journal are those of the model's walk |
| `read_message` | `reading` | The same, with the text that is left |
| `TransportState`, `StatelessTransportState` | `stands` | The two directions hold the two channels |

## Not in the state

- `e` of a message that failed: it stays in the object and is on. `unchanged` says that no later call reads it, and `stopped` which pair it is.
- What the hash object was given last, and the cipher of the handshake before there is a key: no later call reads them. `settled` says what they are after a message, and `stopped` after a
  refused one, by the state and the last token of some first part of the message.
- The two ciphers for the transport keys before Split(): as the resolver gave them.
- `my_turn`: the parity of the position.
