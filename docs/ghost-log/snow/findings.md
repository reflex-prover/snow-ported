# snow: findings

Pin: 0d4eb159. Main: b202ffc (2026-12-25).

| Finding | At the pin | On main | Public reference |
|---|---|---|---|
| F1: undisclosed | yes | yes | none |
| GHSA-hxgq-9wwm-g797: a message that fails and is written again uses a key and nonce for two different texts | fixed (0.10.2) | fixed | [GHSA-hxgq-9wwm-g797](https://github.com/mcginty/snow/security/advisories/GHSA-hxgq-9wwm-g797) |

`scripts/snow/recovery.sh` shows the second on unmodified releases ([recovery.log](evidence/recovery.log)).

## F1: undisclosed

Its description, witness and controls are kept outside this repository.

## GHSA-hxgq-9wwm-g797

Up to 0.10.1 the checkpoint had no nonce and no cipher key of the handshake. After an error in the third message of XX, a second attempt encrypted
with a key and nonce that had been used, and for another text when the application changed the payload. Upstream fixed it in
[1727bba8](https://github.com/mcginty/snow/commit/1727bba89f9b576d17db102811ad50da51ef6af2): the checkpoint has both, and `SymmetricState::restore` sets them again. The port has the fixed code. The control that takes these lines out is rejected.

Two more advisories are of the same kind, and the claim covers them: [GHSA-7g9j-g5jg-3vv3](https://github.com/mcginty/snow/security/advisories/GHSA-7g9j-g5jg-3vv3), a nonce that went on after a
message that did not authenticate (clause 3 in the transport phase; a control puts it back), and the remote static key that was cut short after the
handshake, which is in what the application is shown (`shown`).

## Documentation

The comments of `write_message` name one error of the ones it can return (`Error::Input`). That a refused call leaves the session as it was is said
nowhere in snow's documentation: we have it from the code, a comment on the `Checkpoint` trait and the advisory.

`was_write_payload_encrypted` "will return `true` if the *previous* write payload was encrypted". It says whether there is a handshake key at the time it is called. The two
are the same right after `write_message`, but not once a message was read: in NN the initiator's first payload goes out in clear, and after the
answer the function returns `true`. The port and the claim keep the code's meaning (`source: code`).
