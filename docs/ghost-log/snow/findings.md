# snow: findings

Pin: 0d4eb159. Main: b202ffc (2026-12-25).

| Finding | At the pin | On main | Public reference |
|---|---|---|---|
| F1: a message that fails after its static key was encrypted uses that key and nonce again when it is written once more | yes | yes | none found |
| GHSA-hxgq-9wwm-g797: a message that fails and is written again uses a key and nonce for two different texts | fixed (0.10.2) | fixed | [GHSA-hxgq-9wwm-g797](https://github.com/mcginty/snow/security/advisories/GHSA-hxgq-9wwm-g797) |

`scripts/snow/recovery.sh` shows both on unmodified upstream ([recovery.log](evidence/recovery.log)). F1 is also in the releases 0.10.3, the newest, and 0.9.7:
[witness](../../../scripts/snow/witness/) uses only snow's public API, and [output.txt](../../../scripts/snow/witness/output.txt) is what it printed.

F1 was reported to snow on 2026-12-27 as [#230](https://github.com/mcginty/snow/issues/230), with a test and a patch. We treat it as an ordinary bug, because we know of no way to use it. It is what the fix of
[GHSA-hxgq-9wwm-g797](#ghsa-hxgq-9wwm-g797) left.

## F1: the static key is encrypted a second time under the same key and nonce

**Where.** `HandshakeState::_write_message`, handshakestate.rs:245-257 at the pin, encrypts the static key when it comes to the token "s". What follows can
still fail:
- a pre-shared key that is missing (263);
- DH() (267);
- the length of the whole message, which is checked last (276).

`write_message` then restores the state (212), the nonce included. The application's next attempt encrypts the static key again, with the same key and
nonce.

**When.** The message has an "s" that is encrypted and no "e" of its own: message 3 of XX, XN, XK and their variants. Where the same message has an
"e", the next attempt draws another one and the keys differ. The simplest way there is a buffer that has room for the static key and not for the
payload.

**What it means.** Clause 1 is broken as it is written: one key and nonce, two uses of ENCRYPT. The text and the additional data are the
same both times, so the ciphertext is the same too, and the second use shows an observer nothing new. We do not see a way to use it. The peer accepts the
message of the second attempt.

**Fix in the port.** Before the static key is encrypted, `check_rest` looks at everything that can still fail: each pre-shared key and DH of the
remaining tokens, and the length of the whole message. When it passes, nothing after it fails. The order of the errors changes only where two reasons hold at once.
Its cost is one more DH for each such token.

**Controls.**
- upstream's code put back is rejected;
- a check of the size only, and one of the keys only, are rejected;
- another fix, the size checked before the keys, verifies.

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
