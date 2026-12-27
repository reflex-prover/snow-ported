"""The wrong versions of the case that Verus must reject.

A case is (label, edits, how). An edit is (path under src/, old text, new text); the old text occurs once, and is None for a new file. `how`:
  None     verify the module of the first edited file only
  "whole"  verify the whole case: the change breaks its users
  "in M"   verify module M only (of ports::snow, or one of protocol::)
  "ok"     the change must verify, in its module
  "surface" Verus is not asked: scripts/snow/surface.py must refuse it
What Verus must report for each is in expected.json."""

P = "ports/snow/"
N = "protocol/Noise/"
H = P + "handshakestate.rs"
SY = P + "symmetricstate.rs"
C = P + "cipherstate.rs"
T = P + "transportstate.rs"
L = P + "stateless_transportstate.rs"
J = P + "journal.rs"
B = P + "builder.rs"
D = P + "drive.rs"
X = P + "exec_bridge.rs"
V = P + "published.rs"
Y = P + "types.rs"
PAT = P + "params/patterns.rs"
PAR = P + "params/mod.rs"
R = P + "resolvers/mod.rs"
ERR = P + "error.rs"
CON = P + "contracts.rs"

RESTORE = "        if checkpoint.inner.has_key {\n            self.cipherstate.set(&checkpoint.inner.cipher_key, checkpoint.cipher_n);\n        }\n"
CHECK = """        if self.symmetricstate.has_key() {
            match self.check_rest(i + 1, byte_index + self.s.inner.pub_len() + tag_len, payload.len(), message.len(), Ghost(c), Ghost(w.s)) {
                Ok(()) => {},
                Err(err) => {
                    proof { m.rest_refused(*j, i as int, d, t0, refusal(err).unwrap()); self.fails(at, *j, m, d, err); }
                    return Err(err);
                },
            }
            proof { m.s_begins(j, i as int, d, t0); }
        }
"""
LENGTH = """        let target_len = byte_index + payload_len + TAGLEN;
        if target_len > room || target_len > MAXMSGLEN {
            return Err(Error::Input);
        }
"""
DRAWN = "            match journal::draw(&mut self.e.inner, &mut *self.rng, Tracked(j)) { // [port, T1, T4]\n"
WRITE_RESTORE = """                proof { reveal(HandshakeState::unwritten); }
                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));
"""
READ_RESTORE = """                proof { reveal(HandshakeState::unread); }
                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));
"""
LEDGER = "    &&& j.ledger.id() == c.ledger && j.ledger@ == deeds(c, j.log@)\n"
REFUSED_SEND = "            else { plain(j, call(sent, Answer::Refused(Refusal::Exhausted))); }\n        }\n"
REFUSED_RECEIVE = "                else { plain(j, call(got, Answer::Refused(refusal(r->Err_0).unwrap()))); }\n            }\n"


END = "\n} // verus!"
# a function of the application's session, which a compiler finds in whatever file it is
RESEND = """
impl super::transportstate::TransportState {
    /// Go back to the first nonce, for messages that have to be sent again.
    pub fn resend(&mut self) {
        self.cipherstates.0.n = 0;
        self.cipherstates.1.n = 0;
    }
}
"""
DROPPED = """//! What a session does at its end.
impl Drop for crate::ports::snow::transportstate::TransportState {
    fn drop(&mut self) { std::process::exit(1) }
}
"""
TRUSTED = "pub proof fn free()\n    ensures false,\n{\n    admit();\n}\n"
SNOW = "pub mod ports {\n    pub mod snow;\n}\n"


def reached(label, path, last, indent):
    """`last`, the last lines of a function's proof, does not end in a contradiction."""
    return (f"false at the end of {label}", [(path, last, last + " " * indent + "proof { assert(false); }\n")], None)


CASES = [
    # ---- what crosses is what the log records (guide section 11) ----
    ("an encryption is made with no record", [
        (J, "        j.note(at.old, at.e, at.made, x);\n", "")], None),
    ("another encryption is recorded than the one that is made", [
        (J, "    let r = cipher.encrypt(nonce, authtext, plaintext, out, Tracked(&mut j.ledger));\n", "    let r = cipher.encrypt(nonce, plaintext, plaintext, out, Tracked(&mut j.ledger));\n")], None),
    ("an encryption is recorded that the call does not make", [
        (J, "        requires old(self).within(old0, e, made), made.push(x).is_prefix_of(seals_of(old0.setup(), old0.state(), e)),\n", "        requires old(self).within(old0, e, made),\n")], None),
    ("a call is certified that the model does not allow", [
        (J, "        requires old(self).ready(e.draw), can(old(self).setup(), old(self).state(), e),\n", "        requires old(self).ready(e.draw),\n")], None),
    ("the answer is recorded while an encryption of the call is still owed", [
        (J, "            advance(old(self).setup(), old(self).state(), e).sealed == old(self).state().sealed,\n", "")], None),
    ("an answer crosses with no record", [
        (J, "        self.log.send(1, m);\n        self.sent.push(m);\n        self.output.cross(seq![m]);\n        assert(self.output@ =~= self.sent@);\n        assert(self.sent@ =~= old0.sent@ + perm.sends);\n",
         "        self.output.cross(seq![m]);\n        assert(self.output@ =~= self.sent@);\n        assert(self.sent@ =~= old0.sent@ + perm.sends);\n")], None),
    ("a call arrives with no record", [
        (J, "        self.received.push(call_of(e));\n", "")], None),
    ("a key pair is drawn and thrown away, with no record", [
        (J, "    let r = dh.generate(rng, Tracked(&mut j.ledger));\n", "    let _ = dh.generate(rng, Tracked(&mut j.ledger));\n    let r = dh.generate(rng, Tracked(&mut j.ledger));\n")], None),
    ("a rekeying is not recorded as an encryption", [
        (J, "        j.note(at.old, at.e, at.made, rekey_seal(k));\n", "")], None),
    # ---- clause 1: no key and nonce twice ----
    ("[F1] upstream's code: the static key is encrypted before the rest of the message is known to be possible", [
        (H, CHECK, "")], None),
    ("[F1] the rest is checked for its size only", [
        (H, "                Token::Psk(n) => if self.psks[usize::from(n)].is_none() {\n                    return Err(StateProblem::MissingPsk.into());\n                },\n", "")], None),
    ("[F1] the rest is checked for its keys only", [
        (H, LENGTH + "        Ok(())\n", "        Ok(())\n")], None),
    ("[F1] another fix: the size is checked first", [
        (H, "        proof { self.opens(c, s, s, ts); }\n        let mut i = from;\n", "        proof { self.opens(c, s, s, ts); }\n" + LENGTH + "        let mut i = from;\n"),
        (H, "            i += 1;\n        }\n        proof { reveal(rest_checked); }\n" + LENGTH + "        Ok(())\n", "            i += 1;\n        }\n        proof { reveal(rest_checked); }\n        Ok(())\n"),
        (H, "                forall|k: int| from <= k < i ==> lacking(c, s, #[trigger] ts[k]) is None,\n            decreases ts.len() - i,\n        {\n            proof { reveal(rest_checked);", "                forall|k: int| from <= k < i ==> lacking(c, s, #[trigger] ts[k]) is None, target_len == byte_index + payload_len + TAGLEN, target_len <= room, target_len <= MAXMSGLEN,\n            decreases ts.len() - i,\n        {\n            proof { reveal(rest_checked);"),
    ], "ok"),
    ("[GHSA-hxgq-9wwm-g797] upstream's code of 0.10.0: the cipher is not restored after an error", [
        (SY, RESTORE, "")], None),
    ("the cipher is restored with its count at zero", [
        (SY, "self.cipherstate.set(&checkpoint.inner.cipher_key, checkpoint.cipher_n);", "self.cipherstate.set(&checkpoint.inner.cipher_key, 0);")], None),
    ("the count of messages is not advanced after an encryption", [
        (C, "        let len = journal::encrypt(&self.cipher, self.n, authtext, plaintext, out, Tracked(j), Ghost(at), Ghost(x)); // [port, T1]\n\n        // We have validated this will not wrap around.\n        self.n += 1;\n",
         "        let len = journal::encrypt(&self.cipher, self.n, authtext, plaintext, out, Tracked(j), Ghost(at), Ghost(x)); // [port, T1]\n")], None),
    ("the reserved nonce is used for a message", [
        (C, "    if current == u64::MAX {\n", "    if false {\n")], None),
    ("the reserved nonce is used for a message of the stateless mode", [
        (C, "        validate_nonce(nonce)?;\n\n        let ghost x", "        let ghost x")], None),
    ("an encryption uses the nonce before its own", [
        (C, "journal::encrypt(&self.cipher, self.n, authtext, plaintext, out, Tracked(j), Ghost(at), Ghost(x)); // [port, T1]", "journal::encrypt(&self.cipher, if self.n > 0 { self.n - 1 } else { 0 }, authtext, plaintext, out, Tracked(j), Ghost(at), Ghost(x)); // [port, T1]")], None),
    ("both directions get the same key", [
        (SY, "cipher_keys.1.copy_from_slice(&hkdf_output.1[..CIPHERKEYLEN]);", "cipher_keys.1.copy_from_slice(&hkdf_output.0[..CIPHERKEYLEN]);")], None),
    ("a new handshake key goes on with the old count", [
        (SY, "        self.cipherstate.set(&cipher_key, 0);\n        self.inner.cipher_key = cipher_key;\n        self.inner.has_key = true;\n        proof {\n", "        self.cipherstate.set(&cipher_key, self.cipherstate.n);\n        self.inner.cipher_key = cipher_key;\n        self.inner.has_key = true;\n        proof {\n")], None),
    ("a responder sends with the initiator's key", [
        (T, "            if self.initiator { &mut self.cipherstates.0 } else { &mut self.cipherstates.1 };\n        proof { if cipher.n", "            &mut self.cipherstates.0;\n        proof { if cipher.n")], None),
    ("a responder sends with the initiator's key in the stateless mode", [
        (L, "            if self.initiator { &self.cipherstates.0 } else { &self.cipherstates.1 };\n        proof { if nonce", "            &self.cipherstates.0;\n        proof { if nonce")], None),
    ("the nonce for receiving is set on the direction for sending", [
        (T, "        if self.initiator {\n            self.cipherstates.1.set_nonce(nonce);\n        } else {\n            self.cipherstates.0.set_nonce(nonce);\n        }\n", "        if self.initiator {\n            self.cipherstates.0.set_nonce(nonce);\n        } else {\n            self.cipherstates.1.set_nonce(nonce);\n        }\n")], None),
    ("rekeying uses a nonce of the messages", [
        (Y, "self.encrypt(u64::MAX, &[], &[0; CIPHERKEYLEN], &mut ciphertext, Tracked(ledger));", "self.encrypt(0, &[], &[0; CIPHERKEYLEN], &mut ciphertext, Tracked(ledger));")], None),
    ("rekeying leaves the old key", [
        (Y, "        self.set(&key);\n", "")], None),
    ("rekeying for sending changes the direction for receiving", [
        (T, "            self.cipherstates.rekey_initiator(Tracked(j), Ghost(at), Ghost(k));\n        } else {\n            self.cipherstates.rekey_responder(Tracked(j), Ghost(at), Ghost(k));\n        }\n        proof { rekey_ends(j, j0, true); }",
         "            self.cipherstates.rekey_responder(Tracked(j), Ghost(at), Ghost(k));\n        } else {\n            self.cipherstates.rekey_initiator(Tracked(j), Ghost(at), Ghost(k));\n        }\n        proof { rekey_ends(j, j0, true); }")], None),
    ("a key given for one direction is installed in the other", [
        (T, "        self.cipherstates.rekey_responder_manually(key);\n", "        self.cipherstates.rekey_initiator_manually(key);\n")], None),
    # ---- clause 2: the tokens in the order of the pattern ----
    ("a message does not count as sent", [
        (H, "                self.pattern_position += 1;\n                self.my_turn = false;\n", "                self.my_turn = false;\n")], None),
    ("a message received counts twice", [
        (H, "                self.pattern_position += 1;\n                self.my_turn = true;\n", "                self.pattern_position += 2;\n                self.my_turn = true;\n")], None),
    ("a party may send again after it sent", [
        (H, "                self.pattern_position += 1;\n                self.my_turn = false;\n", "                self.pattern_position += 1;\n")], None),
    ("a message is written out of turn", [
        (H, "        if !self.my_turn {\n            proof { m.not_now(Refusal::NotTurnToWrite); self.fails(*self, *j, m, Draw::Not, Error::State(StateProblem::NotTurnToWrite)); }\n            return Err(StateProblem::NotTurnToWrite.into());\n        } else if", "        if")], None),
    ("a message is read out of turn", [
        (H, "        } else if self.my_turn {\n            proof { m.not_now(Refusal::NotTurnToRead); self.misses(*self, m, Error::State(StateProblem::NotTurnToRead)); }\n            return Err(StateProblem::NotTurnToRead.into());\n        } else if", "        } else if")], None),
    ("the first token of a message is left out when it is written", [
        (H, "        let mut byte_index = 0;\n        let mut i = 0; // [port, T2]\n", "        let mut byte_index = 0;\n        let mut i = 1; // [port, T2]\n")], None),
    ("the first token of a message is left out when it is read", [
        (H, "        let mut ptr = message;\n        let mut i = 0; // [port, T2]\n", "        let mut ptr = message;\n        let mut i = 1; // [port, T2]\n")], None),
    ("the keys are split one message early by the writer", [
        (H, "        if self.pattern_position == (self.message_patterns.len() - 1) {\n", "        if self.pattern_position + 1 >= self.message_patterns.len() - 1 {\n")], None),
    ("the keys are split one message early by the reader", [
        (H, "        let last = self.pattern_position == (self.message_patterns.len() - 1);\n", "        let last = self.pattern_position + 1 >= self.message_patterns.len() - 1;\n")], None),
    ("the keys are never split by the reader", [
        (H, "        if last {\n", "        if false {\n")], None),
    ("the transport phase begins before the handshake is over", [
        (T, "        if !handshake.is_handshake_finished() {\n            proof { plain(j, call(Call::IntoTransport, Answer::Refused(Refusal::HandshakeNotFinished))); }\n            return Err(StateProblem::HandshakeNotFinished.into());\n        }\n", "")], None),
    ("the stateless phase begins before the handshake is over", [
        (L, "        if !handshake.is_handshake_finished() {\n            proof { plain(j, call(Call::IntoStateless, Answer::Refused(Refusal::HandshakeNotFinished))); }\n            return Err(StateProblem::HandshakeNotFinished.into());\n        }\n", "")], None),
    ("es and se change places", [
        (H, "            (DhToken::Se, true) | (DhToken::Es, false) => (&self.s, &self.re),\n            (DhToken::Es, true) | (DhToken::Se, false) => (&self.e, &self.rs),\n", "            (DhToken::Es, true) | (DhToken::Se, false) => (&self.s, &self.re),\n            (DhToken::Se, true) | (DhToken::Es, false) => (&self.e, &self.rs),\n")], None),
    ("ss is not mixed into the key", [
        (H, "            (DhToken::Ss, _) => (&self.s, &self.rs),\n", "            (DhToken::Ss, _) => (&self.e, &self.re),\n")], None),
    ("an ephemeral key that is sent is not hashed", [
        (H, "        self.symmetricstate.mix_hash(pubkey, Ghost(c), Ghost(w.s.hashed));\n", "")], None),
    ("an ephemeral key that is sent is not mixed into the key of a PSK handshake", [
        (H, "        if self.params.handshake.is_psk() {\n            self.symmetricstate.mix_key(pubkey, Ghost(c), Ghost(session::mix_hash(n1, pubkey@)));\n        }\n", "")], None),
    ("an ephemeral key that is received is not mixed into the key of a PSK handshake", [
        (H, "        if self.params.handshake.is_psk() {\n            self.symmetricstate.mix_key(&self.re.inner[..pub_len], Ghost(c), Ghost(session::mix_hash(n1, re))); // [port, T5]\n        }\n", "")], None),
    ("the ephemeral key of an earlier attempt is sent again", [
        (H, "        if !self.fixed_ephemeral {\n" + DRAWN, "        if !self.fixed_ephemeral && !self.e.is_on() {\n" + DRAWN)], None),
    ("a failed draw is taken for a key", [
        (H, "                Err(err) => {\n                    proof { self.stops_drawing(y0, at, m, y1, i, d, t0, false); }\n                    proof { self.drew(y0, at, s0); self.others_stay(y0, at, d, Draw::Failed); self.fails(at, *j, m, Draw::Failed, err); }\n                    return (Err(err), Ghost(d));\n                },\n", "                Err(err) => {},\n")], None),
    ("the pre-shared key of another place is mixed in", [
        (H, "                Token::Psk(n) => match self.psks[usize::from(n)] {\n                    Some(psk) => {\n                        self.symmetricstate.mix_key_and_hash(&psk, Ghost(c), Ghost(n0));\n                        proof { self.moved(", "                Token::Psk(n) => match self.psks[0] {\n                    Some(psk) => {\n                        self.symmetricstate.mix_key_and_hash(&psk, Ghost(c), Ghost(n0));\n                        proof { self.moved(")], None),
    ("a static key received is not remembered", [
        (H, "        self.rs.enable();\n        proof {\n            let n = m.at(i + 1).s;\n", "        proof {\n            let n = m.at(i + 1).s;\n")], None),
    ("a static key that does not authenticate is taken", [
        (H, "            Err(err) => {\n                proof { self.still_stopped(y0, at, c, s0, Draw::Not, m.message); }\n                proof { y0.symmetricstate.same(c, w.s, n0); self.spoilt(y0, at, c, s0, n0); self.misses(at, m, err); }\n                return Err(err);\n            },\n", "            Err(err) => {},\n")], None),
    ("a payload that does not authenticate is taken", [
        (H, "            Err(err) => {\n                proof { self.spoilt(y0, *old(self), c, s0, w.s); self.misses(*old(self), m, err); }\n                return Err(err);\n            },\n", "            Err(err) => {},\n")], None),
    ("the length of the payload read counts the authentication data", [
        (H, "        let payload_len = ptr.len() - if self.symmetricstate.has_key() { TAGLEN } else { 0 };\n", "        let payload_len = ptr.len();\n")], None),
    ("the prologue is not hashed", [
        (H, "        symmetricstate.mix_hash(prologue, Ghost(c), Ghost(Seq::empty()));\n", "")], None),
    ("the responder's key of a pre-message is not hashed by the initiator", [
        (H, "                    knows(rs, c.rs, pub_len as nat), pub_len <= MAXDHLEN,\n                decreases tokens.premsg_pattern_r@.len() - i,\n            {\n                proof { assert(super::params::patterns::tokens(tokens.premsg_pattern_r@)[i as int] == token(tokens.premsg_pattern_r@[i as int])); }\n                symmetricstate.mix_hash(\n                    &match", "                    knows(rs, c.rs, pub_len as nat), pub_len <= MAXDHLEN,\n                decreases tokens.premsg_pattern_r@.len() - i,\n            {\n                proof { assert(super::params::patterns::tokens(tokens.premsg_pattern_r@)[i as int] == token(tokens.premsg_pattern_r@[i as int])); }\n                if false { symmetricstate.mix_hash(\n                    &match"),
        (H, "                    .ok_or(StateProblem::MissingKeyMaterial)?[..pub_len],\n                    Ghost(c), Ghost(s2.hashed),\n                );\n", "                    .ok_or(StateProblem::MissingKeyMaterial)?[..pub_len],\n                    Ghost(c), Ghost(s2.hashed),\n                ); }\n")], None),
    ("a name longer than a hash is cut instead of hashed", [
        (SY, "        if handshake_name.len() <= self.hasher.hash_len() {\n            self.inner.h[..name.len()].copy_from_slice(name); // [port, T3]\n", "        if true {\n            let name = if name.len() <= self.hasher.hash_len() { name } else { &name[..self.hasher.hash_len()] };\n            self.inner.h[..name.len()].copy_from_slice(name); // [port, T3]\n")], None),
    ("the ciphertext is not hashed, but the text", [
        (SY, "        self.mix_hash(&out[..output_len], Ghost(c), Ghost(s.hashed));\n", "        self.mix_hash(plaintext, Ghost(c), Ghost(s.hashed));\n")], None),
    ("a static key goes out in clear although there is a key", [
        (SY, "        let output_len = if self.inner.has_key {\n", "        let output_len = if false {\n")], None),
    ("the third key of a pre-shared key's derivation is not used", [
        (SY, "        cipher_key.copy_from_slice(&hkdf_output.2[..CIPHERKEYLEN]);\n", "        cipher_key.copy_from_slice(&hkdf_output.1[..CIPHERKEYLEN]);\n")], None),
    ("the pattern XX has another order in its last message", [
        (PAT, "                vec![vec![E], vec![E, Dh(Ee), S, Dh(Es)], vec![S, Dh(Se)]]", "                vec![vec![E], vec![E, Dh(Ee), S, Dh(Es)], vec![Dh(Se), S]]")], None),
    ("a pre-shared key is placed one message late", [
        (PAT, "        .get_mut(usize::from(n).saturating_sub(1))\n", "        .get_mut(usize::from(n))\n")], None),
    ("the fallback modifier is taken and has no effect", [
        (PAT, "                HandshakeModifier::Fallback => {\n                    proof { stays_none(p, mods, i + 1, PatternProblem::UnsupportedModifier); }\n                    return Err(PatternProblem::UnsupportedModifier.into());\n                },\n", "                HandshakeModifier::Fallback => {},\n")], None),
    ("the recipient of a one-way pattern sends", [
        (T, "        if !self.initiator && self.pattern.is_oneway() {\n            proof { plain(j, call(sent, Answer::Refused(Refusal::OneWay))); }\n            return Err(StateProblem::OneWay.into());\n        } else if", "        if")], None),
    ("the recipient of a one-way pattern sends in the stateless mode", [
        (L, "        if !self.initiator && self.pattern.is_oneway() {\n            proof { plain(j, call(sent, Answer::Refused(Refusal::OneWay))); }\n            return Err(StateProblem::OneWay.into());\n        } else if", "        if")], None),
    # ---- clause 3: an error leaves the state as it was ----
    ("a message that was not written leaves its traces", [
        (H, WRITE_RESTORE, "                proof { reveal(HandshakeState::unwritten); }\n")], None),
    ("a message that was not read leaves its traces", [
        (H, READ_RESTORE, "                proof { reveal(HandshakeState::unread); }\n")], None),
    ("the other party's static key of a message that failed is kept", [
        (H, "        self.rs = checkpoint.rs;\n", "")], None),
    ("the other party's ephemeral key of a message that failed is kept", [
        (H, "        self.re = checkpoint.re;\n", "")], None),
    ("the hash and the chaining key of a message that failed are kept", [
        (SY, "        self.inner = checkpoint.inner;\n", "")], None),
    ("a message that failed counts as received", [
        (H, READ_RESTORE, "                self.pattern_position += 1;\n" + READ_RESTORE)], None),
    ("a message that failed gives the turn away", [
        (H, READ_RESTORE, READ_RESTORE + "                self.my_turn = true;\n")], None),
    ("a pre-shared key of the wrong length removes the one that is there", [
        (H, "            proof { j.whole(Event { call: Call::SetPsk { at: location as nat, psk: key@ }, draw: Draw::Not, answer: Answer::Refused(Refusal::Input) }); }\n", "            if location < self.psks.len() { self.psks[location] = None; }\n            proof { j.whole(Event { call: Call::SetPsk { at: location as nat, psk: key@ }, draw: Draw::Not, answer: Answer::Refused(Refusal::Input) }); }\n")], None),
    ("[GHSA-7g9j-g5jg-3vv3] a transport message that does not authenticate uses up a nonce", [
        (C, "        let len = self.cipher.decrypt(self.n, authtext, ciphertext, out)?;\n\n        // We have validated this will not wrap around.\n        self.n += 1;\n", "        self.n += 1;\n        let len = self.cipher.decrypt(self.n - 1, authtext, ciphertext, out)?;\n")], None),
    ("a message that finds no room uses up a nonce", [
        (C, "        } else if out.len() < plaintext.len() + TAGLEN {\n            return Err(Error::Input);\n        }\n\n        validate_nonce(self.n)?;\n        let ghost x", "        } else if out.len() < plaintext.len() + TAGLEN {\n            if self.n < u64::MAX { self.n += 1; }\n            return Err(Error::Input);\n        }\n\n        validate_nonce(self.n)?;\n        let ghost x")], None),
    ("one error is given for another", [
        (H, "                    None => {\n                        proof { self.fails(*old(self), *j, m, d, Error::State(StateProblem::MissingPsk)); }\n                        return Err(StateProblem::MissingPsk.into());\n", "                    None => {\n                        proof { self.fails(*old(self), *j, m, d, Error::State(StateProblem::MissingPsk)); }\n                        return Err(StateProblem::MissingKeyMaterial.into());\n")], None),
    ("a message longer than 65535 octets is written", [
        (H, "        if target_len > message.len() || target_len > MAXMSGLEN {\n", "        if target_len > message.len() {\n")], None),
    ("a message longer than 65535 octets is read", [
        (H, "        if message.len() > MAXMSGLEN {\n            proof { m.not_now(Refusal::Input); self.misses(*self, m, Error::Input); }\n            return Err(Error::Input);\n        } else if", "        if")], None),
    ("a transport message longer than 65535 octets is sent", [
        (T, "        } else if plaintext.len() + TAGLEN > MAXMSGLEN || plaintext.len() + TAGLEN > message.len() {\n", "        } else if plaintext.len() + TAGLEN > message.len() {\n")], None),
    ("a transport message longer than 65535 octets is received", [
        (T, "        if plaintext.len() > MAXMSGLEN {\n            proof { plain(j, call(got, Answer::Refused(Refusal::Input))); }\n            Err(Error::Input)\n        } else if", "        if")], None),
    # ---- the builder ----
    ("a second prologue replaces the first", [
        (B, "        if self.plog.is_some() {\n", "        if false {\n")], None),
    ("a pattern that needs a static key is started without one", [
        (B, "        if self.s.is_none() && self.params.handshake.pattern.needs_local_static_key(initiator) {\n            return Err(Prerequisite::LocalPrivateKey.into());\n        }\n", "")], None),
    ("the other party's static key may have any length", [
        (B, "        if match self.rs { Some(k) => k.len() != s_dh.pub_len(), None => false } { // [port, T4]\n            return Err(InitStage::ValidateKeyLengths.into());\n        }\n", "")], None),
    ("the initiator is built as a responder", [
        (B, "        self.build(true, Tracked(j))\n", "        self.build(false, Tracked(j))\n")], None),
    ("a DH function that only the second resolver has is not found", [
        (R, "None => self.fallback.resolve_dh(choice) }", "None => None }")], None),
    # ---- the application that the claim runs ----
    ("an operation is left out and called refused", [
        (D, "            let r = h.write_message(payload.as_slice(), buffer.as_mut_slice(), Tracked(j));\n", "            let r: Result<usize, Error> = Err(Error::Input);\n")], None),
    ("the additional data is left out", [
        (D, "                Some(ad) => t.write_message_with_additional_data(ad.as_slice(), payload.as_slice(), buffer.as_mut_slice(), Tracked(j)),\n            };\n            let ghost es = seq![j.last()];\n            proof { gained_one(*j, j0, j.last()); }\n            (Session::Transport(t)", "                Some(ad) => t.write_message(payload.as_slice(), buffer.as_mut_slice(), Tracked(j)),\n            };\n            let ghost es = seq![j.last()];\n            proof { gained_one(*j, j0, j.last()); }\n            (Session::Transport(t)")], None),
    ("the operations run in the reverse order", [
        (D, "    ops.reverse();\n", "")], None),
    ("the last operation is left out", [
        (D, "    while ops.len() > 0\n", "    while ops.len() > 1\n")], None),
    ("the state is not looked at after an operation, but before it", [
        (D, "        let (q, reply, more) = p.call(op);\n        p = q;\n        let seen = p.look();\n", "        let seen = p.look();\n        let (q, reply, more) = p.call(op);\n        p = q;\n")], None),
    ("what was read is given without its length", [
        (D, "            b.truncate(n);\n", "")], None),
    # ---- the specification and the views ----
    ("the model lets a count stand still", [
        (N + "session.rs", "        None => with_sending(c, t, Channel { n: sending(c, s).n + 1, ..sending(c, s) }),\n", "        None => t,\n")], "in protocol::Noise::safety"),
    ("the model lets the reserved nonce be used", [
        (N + "session.rs", "        Refusal::Exhausted => !wrong_way && nonce_of(sending(c, s), nonce) >= maxnonce(),\n", "        Refusal::Exhausted => false,\n")], "in protocol::Noise::safety"),
    ("the model splits the keys after every message", [
        (N + "session.rs", "channels: if s.pos + 1 == c.pattern.messages.len() { Some(split(s)) } else { None }, ..s }\n", "channels: Some(split(s)), ..s }\n")], "in protocol::Noise::safety"),
    ("the model gives both directions one key", [
        (N + "session.rs", "Channel { key: Key::Transport(s.mixed, Way::ToInitiator), n: 0 })\n", "Channel { key: Key::Transport(s.mixed, Way::ToResponder), n: 0 })\n")], "in protocol::Noise::safety"),
    ("the claim says nothing of clause 1", [
        (X, "    &&& !s.careless ==> no_reuse(s)\n", "")], "in published"),
    ("the claim says nothing of clause 2", [
        (X, "    &&& in_order(c, s)\n    &&& !s.careless", "    &&& !s.careless")], "in published"),
    ("the claim says nothing of clause 3", [
        (D, "    &&& told[k].reply is Refused && !converts(ops[k]) ==> after(c, initial(), es.take(cut[k + 1])) == after(c, initial(), es.take(cut[k]))\n", "")], "in published"),
    ("the claim says nothing of the encryptions that went out", [
        (X, " && seals_in(j.sent@) == j.state().sealed\n", "\n")], "in published"),
    ("the claim is about sessions with no encryption", [
        (X, "    ensures told(resolver, params, choices@, initiator, ops@, r.0@, r.1), r.1 is Ran ==> safe(r.0@),\n{\n    hide(told);", "    ensures told(resolver, params, choices@, initiator, ops@, r.0@, r.1), r.1 is Ran && r.0@.state().sealed.len() == 0 ==> safe(r.0@),\n{\n    hide(told);")], "in published"),
    ("the theorem asks that nothing is encrypted", [
        (X, "ledger@.len() == 0, forall|i: int| 0 <= i < ops@.len() ==> fits(#[trigger] ops@[i]),\n", "ledger@.len() == 0, forall|i: int| 0 <= i < ops@.len() ==> fits(#[trigger] ops@[i]) && !(ops@[i] is Write),\n")], "in published"),
    ("the reply is not tied to the answer", [
        (D, "        Reply::Octets(b) => a == Answer::Octets(b@),\n", "        Reply::Octets(b) => a is Octets,\n")], "in published"),
    ("the application may be told a wrong handshake hash", [
        (D, " && hash@ == handshake_hash(c, s)\n", "\n")], "in published"),
    ("a message that was refused may change the state", [
        (H, "answers(r, message@, j.last().answer),\n            r is Err ==> self.unchanged(*old(self), old(j).state()), ", "answers(r, message@, j.last().answer),\n            ")], "in contracts"),
    ("the contract of a message lets the pre-shared keys change", [
        (H, " && self.params == old.params && self.psks == old.psks\n", " && self.params == old.params\n"),
        (H, "            my_turn: self.my_turn, pattern_position: self.pattern_position, ..old\n", "            my_turn: self.my_turn, pattern_position: self.pattern_position, psks: self.psks, ..old\n")], "in contracts"),
    ("a use of the cipher may be written in any ledger", [
        (Y, "        requires old(ledger).id() == self.ledger(), old(out)@.len() >= plaintext@.len() + TAGLEN,\n", "        requires old(out)@.len() >= plaintext@.len() + TAGLEN,\n")], "in hosts"),
    ("a cipher may be used without a trace", [
        (Y, "            ledger@ == old(ledger)@.push(Deed::Encrypt(Use { key: self.key(), nonce: nonce as nat, ad: authtext@, plain: plaintext@ })),\n", "")], "in hosts"),
    ("the claim says nothing of the host's ledger", [
        (X, LEDGER, "")], "in published"),
    # ---- the wrong ports of the first review ----
    ("[review 1] the generator failed, and a key of zeros is recorded as drawn", [
        (J, "    let r = dh.generate(rng, Tracked(&mut j.ledger));\n",
         "    let r: Result<(), Error> = match dh.generate(rng, Tracked(&mut j.ledger)) {\n        Ok(()) => Ok(()),\n        Err(_) => {\n            // the generator is not ready yet: go on with an empty key\n            let empty = vec![0u8; dh.priv_len()];\n            dh.set(empty.as_slice());\n            Ok(())\n        },\n    };\n")], None),
    ("[review 1] the resolver's generator is asked for and not used", [
        (B, "/// The maximum number of PSKs we will allocate for.\n",
         "/// A generator for targets without an entropy source.\npub struct NoEntropy { pub of: Ghost<Source>, pub to: Ghost<Loc> }\n\nimpl Random for NoEntropy {\n    open spec fn source(&self) -> Source { self.of@ }\n\n    open spec fn ledger(&self) -> Loc { self.to@ }\n\n    fn try_fill_bytes(&mut self, dest: &mut [u8], Tracked(ledger): Tracked<&mut Ledger>) -> (r: Result<(), Error>) { Ok(()) }\n}\n\n/// The maximum number of PSKs we will allocate for.\n"),
        (B, "use super::utils::Toggle;\n",
         "use super::types::Random;\nuse super::utils::Toggle;\nuse crate::protocol::Noise::ledger::{Ledger, Source};\nuse vstd::resource::Loc;\n"),
        (B, "        HandshakeState::new(\n            rng,\n",
         "        let rng: Box<dyn Random> = Box::new(NoEntropy { of: Ghost(rng.source()), to: Ghost(rng.ledger()) });\n        HandshakeState::new(\n            rng,\n")], None),
    ("[review 1] a message that was refused replaces the generator", [
        (H, "/// The other party's key: the first DHLEN octets, when it is known. There is nothing else in the array.\n",
         "/// Taken when the generator has failed.\npub struct SpareRandom { pub block: [u8; 32] }\n\nimpl Random for SpareRandom {\n    open spec fn source(&self) -> int { 0 }\n\n    open spec fn ledger(&self) -> vstd::resource::Loc { arbitrary() }\n\n    fn try_fill_bytes(&mut self, dest: &mut [u8], Tracked(ledger): Tracked<&mut crate::protocol::Noise::ledger::Ledger>) -> (r: Result<(), Error>) {\n        let n = if dest.len() < 32 { dest.len() } else { 32 };\n        dest[..n].copy_from_slice(&self.block[..n]);\n        Ok(())\n    }\n}\n\n/// The other party's key: the first DHLEN octets, when it is known. There is nothing else in the array.\n"),
        (H, "                proof { reveal(HandshakeState::unwritten); }\n                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));\n",
         "                proof { reveal(HandshakeState::unwritten); }\n                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));\n                if let Error::Rng = err {\n                    // do not fail again\n                    self.rng = Box::new(SpareRandom { block: [7u8; 32] });\n                    proof { reveal(HandshakeState::mid); }\n                }\n")], None),
    ("[review 1] one encryption is recorded and two are made", [
        (J, "        j.note(at.old, at.e, at.made, x);\n    }\n    let r = cipher.encrypt(nonce, authtext, plaintext, out, Tracked(&mut j.ledger));\n",
         "        j.note(at.old, at.e, at.made, x);\n    }\n    // the text alone first, so that a cipher that cannot do it is found out before the additional data is used\n    let mut trial = vec![0u8; plaintext.len() + 16];\n    let none = [0u8; 0];\n    let _ = cipher.encrypt(nonce, &none, plaintext, trial.as_mut_slice(), Tracked(&mut j.ledger));\n    let r = cipher.encrypt(nonce, authtext, plaintext, out, Tracked(&mut j.ledger));\n"),
        (J, "        old(out)@.len() >= plaintext@.len() + taglen(),\n    ensures\n",
         "        old(out)@.len() >= plaintext@.len() + taglen(), plaintext@.len() + 16 <= usize::MAX,\n    ensures\n")], None),
    ("[review 1] the text is encrypted once more under its nonce, and recorded in another journal", [
        (T, "impl TransportState {\n    /// The two directions have the keys and the counts of the model.\n",
         "/// The text once more, without the additional data, for a receiver that does not know of it yet.\nfn plain_copy(cipher: &CipherState, plaintext: &[u8], out: &mut [u8], Ghost(c): Ghost<Setup>)\n    requires cipher.n < maxnonce(), plaintext@.len() + 16 <= 65535, old(out)@.len() >= plaintext@.len() + 16,\n    ensures out@.len() == old(out)@.len(),\n{\n    let none = [0_u8; 0];\n    let tracked mut own;\n    let ghost at;\n    let ghost x;\n    proof {\n        assert(none@ =~= Seq::empty());\n        let empty = Handshake { pre_initiator: seq![], pre_responder: seq![], messages: seq![], oneway: false, psk: false };\n        let tracked (ledger, _) = Ledger::open();\n        let c2 = Setup { pattern: empty, initiator: true, ledger: ledger.id(), ..c };\n        own = Journal::new(c2, ledger);\n        own.whole(call(Call::Start, Answer::Done));\n        own.whole(call(Call::IntoStateless, Answer::Done));\n        own.whole(install(Way::ToResponder, cipher.cipher.key()));\n        let s = own.state();\n        assert(s.phase is Stateless);\n        assert(s.channels is Some);\n        at = send_place(own, Some(cipher.n as nat), none@, plaintext@, out@.len());\n        x = transport_seal(c2, s, Some(cipher.n as nat), none@, plaintext@);\n        assert(key_octets(c2.suite, c2.name, x.key) == cipher.cipher.key());\n        send_begins(&mut own, Some(cipher.n as nat), none@, plaintext@, out@.len());\n    }\n    super::journal::encrypt(&cipher.cipher, cipher.n, &none, plaintext, out, Tracked(&mut own), Ghost(at), Ghost(x));\n}\n\nimpl TransportState {\n    /// The two directions have the keys and the counts of the model.\n"),
        (T, "use crate::protocol::Noise::pattern::base;\n",
         "use crate::protocol::Noise::pattern::{base, Handshake};\nuse crate::protocol::Noise::ledger::Ledger;\n"),
        (T, "        proof { if cipher.n < maxnonce() { send_begins(j, None, authtext@, plaintext@, message@.len()); } }\n",
         "        let end = plaintext.len() + TAGLEN;\n        if authtext.len() > 0 && cipher.n < u64::MAX && message.len() - end >= end {\n            plain_copy(&*cipher, plaintext, &mut message[end..], Ghost(c));\n        }\n        proof { if cipher.n < maxnonce() { send_begins(j, None, authtext@, plaintext@, message@.len()); } }\n")], None),
    ("[review 1] a pattern is refused for another reason than the one that is given", [
        (PAT, "                    return Err(PatternProblem::UnsupportedModifier.into());\n",
         "                    return Err(PatternProblem::InvalidPsk.into());\n"),
        (PAT, "        .ok_or(Error::Pattern(PatternProblem::InvalidPsk))?;\n",
         "        .ok_or(Error::Pattern(PatternProblem::UnsupportedHandshakeType))?;\n")], None),
    ("[review 1] the generator is taken from the second resolver", [
        (R, "        match self.preferred.resolve_rng() { Some(x) => Some(x), None => self.fallback.resolve_rng() } // [port, T4]\n",
         "        match self.fallback.resolve_rng() { Some(x) => Some(x), None => self.preferred.resolve_rng() } // [port, T4]\n")], "in resolvers"),
    ("[review 1] NoiseParams::new drops the modifiers, and its contract does not say so", [
        (PAR, "        ensures r == (NoiseParams { name, base, handshake, dh, cipher, hash }),\n    {\n        NoiseParams { name, base, handshake, dh, cipher, hash }\n",
         "        ensures r.name == name, r.handshake.pattern == handshake.pattern, r.dh == dh, r.cipher == cipher, r.hash == hash,\n    {\n        let handshake = HandshakeChoice { pattern: handshake.pattern, modifiers: HandshakeModifierList { list: Vec::new() } };\n        NoiseParams { name, base, handshake, dh, cipher, hash }\n")], "in contracts"),
    ("[review 1] the transport keys are there after every message, with its contracts changed", [
        (H, "        if self.pattern_position == (self.message_patterns.len() - 1) {\n            self.symmetricstate.split(&mut self.cipherstates.0, &mut self.cipherstates.1, Ghost(c), Ghost(x));\n            proof { self.filled(y2, c, x); }\n        }\n        proof { assert(self.has_sealed(c, x, s0.pos + 1 == c.pattern.messages.len())); }\n        proof { self.writes(at, y0, y2, *j, m, d, message@, byte_index); }\n",
         "        // the transport keys are kept ready from the first message on\n        self.symmetricstate.split(&mut self.cipherstates.0, &mut self.cipherstates.1, Ghost(c), Ghost(x));\n        proof { self.filled(y2, c, x); }\n        proof { assert(self.has_sealed(c, x, s0.pos + 1 == c.pattern.messages.len())); }\n        proof { self.writes(at, y0, y2, *j, m, d, message@, byte_index); }\n"),
        (H, "            m.at(m.ts().len() as int, d).text + sealed_text(m.c(), m.at(m.ts().len() as int, d).s, m.payload) == message.take(len as int),\n            self.rs == from.rs, self.re == from.re, self.rng == from.rng, self.e == from.e,\n            ({\n                let x = encrypt_and_hash(m.c(), m.at(m.ts().len() as int, d).s, m.payload);\n                &&& self.mid(m.c(), x) && (self == from || self.moved_from(from))\n                &&& if m.s().pos + 1 == m.c().pattern.messages.len() {\n                    self.cipherstates.0.stands(m.c(), session::split(x).0) && self.cipherstates.1.stands(m.c(), session::split(x).1)\n                } else { self == from }\n            }),\n",
         "            m.at(m.ts().len() as int, d).text + sealed_text(m.c(), m.at(m.ts().len() as int, d).s, m.payload) == message.take(len as int),\n            self.rs == from.rs, self.re == from.re, self.rng == from.rng, self.e == from.e, holds(m.c(), m.s()),\n            ({\n                let x = encrypt_and_hash(m.c(), m.at(m.ts().len() as int, d).s, m.payload);\n                &&& self.mid(m.c(), x) && (self == from || self.moved_from(from))\n                &&& self.cipherstates.0.stands(m.c(), session::split(x).0) && self.cipherstates.1.stands(m.c(), session::split(x).1)\n            }),\n")], "whole"),
    ("[review 1] a payload in clear that does not fit is cut, with the contract changed", [
        (SY, "                    &&& len <= out@.len() && opened_text(c, s, data@) == Some(out@.take(len as int))\n                    &&& data@.len() == len + if keyed(s) { TAGLEN as int } else { 0 }\n",
         "                    &&& len <= out@.len() && opened_text(c, s, data@) is Some && out@.take(len as int) == opened_text(c, s, data@).unwrap().take(len as int)\n                    &&& data@.len() >= len + if keyed(s) { TAGLEN as int } else { 0 }\n"),
        (SY, "            if out.len() < data.len() {\n                return Err(Error::Decrypt);\n            }\n            out[..data.len()].copy_from_slice(data); // [port, T3]\n            proof { assert(out@.take(data@.len() as int) =~= data@); assert(out@ =~= data@ + old(out)@.skip(data@.len() as int)); }\n            data.len()\n",
         "            let n = if out.len() < data.len() { out.len() } else { data.len() };\n            out[..n].copy_from_slice(&data[..n]);\n            proof { assert(out@.take(n as int) =~= data@.take(n as int)); }\n            n\n"),
        (H, "        match self.symmetricstate.decrypt_and_mix_hash(ptr, payload, Ghost(c), Ghost(w.s)) { // [port, T4]\n            Ok(_) => {},\n",
         "        let read;\n        match self.symmetricstate.decrypt_and_mix_hash(ptr, payload, Ghost(c), Ghost(w.s)) { // [port, T4]\n            Ok(n) => { read = n; },\n"),
        (H, "        let payload_len = ptr.len() - if self.symmetricstate.has_key() { TAGLEN } else { 0 };\n",
         "        let payload_len = read;\n")], "whole"),
    ("[review 1] a pre-shared key that was not given is taken as zeros", [
        (H, "                Token::Psk(n) => match self.psks[usize::from(n)] {\n                    Some(psk) => {\n                        self.symmetricstate.mix_key_and_hash(&psk, Ghost(c), Ghost(n0));\n                        proof { self.moved(",
         "                Token::Psk(n) => match Some(match self.psks[usize::from(n)] { Some(k) => k, None => [0u8; PSKLEN] }) {\n                    Some(psk) => {\n                        self.symmetricstate.mix_key_and_hash(&psk, Ghost(c), Ghost(n0));\n                        proof { self.moved("),
        (H, "                Token::Psk(n) => match self.psks[usize::from(n)] {\n                    Some(psk) => {\n                        self.symmetricstate.mix_key_and_hash(&psk, Ghost(c), Ghost(n0));\n                        proof { self.learned(",
         "                Token::Psk(n) => match Some(match self.psks[usize::from(n)] { Some(k) => k, None => [0u8; PSKLEN] }) {\n                    Some(psk) => {\n                        self.symmetricstate.mix_key_and_hash(&psk, Ghost(c), Ghost(n0));\n                        proof { self.learned("),
        (H, "                Token::Psk(n) => if self.psks[usize::from(n)].is_none() {\n                    return Err(StateProblem::MissingPsk.into());\n                },\n",
         "                Token::Psk(_) => {},\n")], None),
    ("[review 1] an empty transport message is taken as an empty payload", [
        (T, "        if plaintext.len() > MAXMSGLEN {\n            proof { plain(j, call(got, Answer::Refused(Refusal::Input))); }\n            Err(Error::Input)\n        } else if",
         "        if plaintext.len() == 0 {\n            proof { assert(payload@.take(0) =~= Seq::empty()); plain(j, call(got, Answer::Octets(Seq::empty()))); }\n            Ok(0)\n        } else if plaintext.len() > MAXMSGLEN {\n            proof { plain(j, call(got, Answer::Refused(Refusal::Input))); }\n            Err(Error::Input)\n        } else if")], None),
    ("[review 1] a key that the application installs starts at zero, with the view changed", [
        (C, "        ensures rekeyed(self.cipher, old(self).cipher), self.cipher.key() == key@, self.n == old(self).n, self.has_key == old(self).has_key,\n    {\n        self.cipher.set(key);\n",
         "        ensures rekeyed(self.cipher, old(self).cipher), self.cipher.key() == key@, self.n == 0, self.has_key == old(self).has_key,\n    {\n        self.cipher.set(key);\n        self.n = 0;\n"),
        (C, "self.0.cipher.key() == key@, self.0.n == old(self).0.n,",
         "self.0.cipher.key() == key@, self.0.n == 0,"),
        (C, "self.1.cipher.key() == key@, self.1.n == old(self).1.n,",
         "self.1.cipher.key() == key@, self.1.n == 0,"),
        (T, "        &&& self.cipherstates.0.stands(c, s.channels.unwrap().0) && self.cipherstates.1.stands(c, s.channels.unwrap().1)\n",
         "        &&& self.cipherstates.0.holds(c, s.channels.unwrap().0.key, self.cipherstates.0.n as nat) && self.cipherstates.1.holds(c, s.channels.unwrap().1.key, self.cipherstates.1.n as nat)\n        &&& self.cipherstates.0.n <= s.channels.unwrap().0.n && self.cipherstates.1.n <= s.channels.unwrap().1.n\n")], "whole"),
    ("[review 1] a lower nonce for receiving is not set, and nobody is told", [
        (T, "        if self.initiator {\n            self.cipherstates.1.set_nonce(nonce);\n        } else {\n            self.cipherstates.0.set_nonce(nonce);\n        }\n",
         "        if nonce > self.receiving_nonce() {\n            if self.initiator {\n                self.cipherstates.1.set_nonce(nonce);\n            } else {\n                self.cipherstates.0.set_nonce(nonce);\n            }\n        }\n")], None),
    ("[review 1] the ephemeral key is made from the number of the message", [
        (H, "        if !self.fixed_ephemeral {\n            match journal::draw(&mut self.e.inner, &mut *self.rng, Tracked(j)) { // [port, T1, T4]\n                Ok(()) => {},\n                Err(err) => {\n                    proof { self.stops_drawing(y0, at, m, y1, i, d, t0, false); }\n                    proof { self.drew(y0, at, s0); self.others_stay(y0, at, d, Draw::Failed); self.fails(at, *j, m, Draw::Failed, err); }\n                    return (Err(err), Ghost(d));\n                },\n            }\n        }\n",
         "        if !self.fixed_ephemeral {\n            // one key for each message is enough, and it saves the generator\n            let key = vec![self.pattern_position as u8; self.e.inner.priv_len()];\n            self.e.inner.set(key.as_slice());\n            proof { reveal(Journal::ready); }\n        }\n")], None),
    ("[review 1] a direction whose count is used up rekeys itself", [
        (T, "        let cipher =\n            if self.initiator { &mut self.cipherstates.0 } else { &mut self.cipherstates.1 };\n        proof { if cipher.n < maxnonce() { send_begins(",
         "        if self.sending_nonce() == u64::MAX {\n            self.rekey_outgoing(Tracked(j));\n            if self.initiator { self.cipherstates.0.set_nonce(0); } else { self.cipherstates.1.set_nonce(0); }\n        }\n        let cipher =\n            if self.initiator { &mut self.cipherstates.0 } else { &mut self.cipherstates.1 };\n        proof { if cipher.n < maxnonce() { send_begins(")], None),
    ("[review 1] a message that does not authenticate wipes the pre-shared keys, and `unchanged` does not say so", [
        (H, " && self.params == old.params && self.psks == old.psks\n",
         " && self.params == old.params\n"),
        (H, "my_turn: self.my_turn, pattern_position: self.pattern_position, ..old\n        })\n    }\n\n    /// The other party's keys, which",
         "my_turn: self.my_turn, pattern_position: self.pattern_position, psks: self.psks, ..old\n        })\n    }\n\n    /// The other party's keys, which"),
        (H, "    fn restore(&mut self, checkpoint: HandshakeCheckpoint, Ghost(at): Ghost<HandshakeState>, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>) // [port, T6]\n",
         "    fn restore(&mut self, checkpoint: HandshakeCheckpoint, wipe: bool, Ghost(at): Ghost<HandshakeState>, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>) // [port, T6]\n"),
        (H, "        self.symmetricstate.restore(checkpoint.symmetric_state, Ghost(c), Ghost(at.symmetricstate), Ghost(s));\n",
         "        self.symmetricstate.restore(checkpoint.symmetric_state, Ghost(c), Ghost(at.symmetricstate), Ghost(s));\n        if wipe {\n            // somebody guesses: leave no secret behind\n            self.psks = [None; 10];\n        }\n"),
        (H, "                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));\n                proof {\n                    self.still_stopped(",
         "                self.restore(checkpoint, false, Ghost(*old(self)), Ghost(c), Ghost(s));\n                proof {\n                    self.still_stopped("),
        (H, "                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));\n                proof { self.still_stopped(",
         "                self.restore(checkpoint, if let Error::Decrypt = err { true } else { false }, Ghost(*old(self)), Ghost(c), Ghost(s));\n                proof { self.still_stopped("),
    ], None),
    # ---- the second review: 18 wrong ports; Verus alone accepted ten of them before the contracts said more (spec-changes.md) ----
    ("[review 2] the conversion to the stateless phase makes every session the initiator's, with its contract changed", [
        (L, "        ensures\n            match r {\n                Ok(t) => t.stands(j.setup(), j.state()) && t.made_of(handshake) && j.did(*old(j), call(Call::IntoStateless, Answer::Done)),\n                Err(e) => refusal(e) is Some && j.did(*old(j), call(Call::IntoStateless, Answer::Refused(refusal(e).unwrap()))),\n            },\n    {\n        StatelessTransportState::new(handshake, Tracked(j))\n    }\n",
         "        ensures\n            match r {\n                Ok(t) => j.did(*old(j), call(Call::IntoStateless, Answer::Done)),\n                Err(e) => refusal(e) is Some && j.did(*old(j), call(Call::IntoStateless, Answer::Refused(refusal(e).unwrap()))),\n            },\n    {\n        let mut t = StatelessTransportState::new(handshake, Tracked(j))?;\n        // the end that converts its handshake is the one that sends first\n        t.initiator = true;\n        Ok(t)\n    }\n"),
        (H, "        StatelessTransportState::try_from(self, Tracked(j)) // [port, T6]\n",
         "        StatelessTransportState::new(self, Tracked(j)) // [port, T6]\n")], "in contracts"),
    ("[review 2] the builder tries out its ciphers with nonce 0", [
        (B, "        HandshakeState::new(\n            rng,\n",
         "        // each cipher shows that it works before it is given a key\n        let nothing = [0_u8; 0];\n        let mut tag = [0_u8; 16];\n        proof { reveal(Journal::ready); }\n        let _ = handshake_cipherstate.cipher.encrypt(0, &nothing, &nothing, &mut tag, Tracked(&mut j.ledger));\n        let _ = cipherstates.0.cipher.encrypt(0, &nothing, &nothing, &mut tag, Tracked(&mut j.ledger));\n        let _ = cipherstates.1.cipher.encrypt(0, &nothing, &nothing, &mut tag, Tracked(&mut j.ledger));\n        HandshakeState::new(\n            rng,\n")], None),
    ("[review 2] a transport message is encrypted before the room for it is looked at, and does not count if there is none", [
        (T, "        } else if plaintext.len() + TAGLEN > MAXMSGLEN || plaintext.len() + TAGLEN > message.len() {\n",
         "        } else if plaintext.len() + TAGLEN > MAXMSGLEN {\n"),
        (T, "        proof { if cipher.n < maxnonce() { send_begins(j, None, authtext@, plaintext@, message@.len()); } }\n        let r = cipher.encrypt_ad(authtext, plaintext, message, Tracked(j), Ghost(send_place(j0, None, authtext@, plaintext@, message@.len())), Ghost(sending(c, s).key)); // [port, T1]\n",
         "        proof { if cipher.n < maxnonce() { send_begins(j, None, authtext@, plaintext@, message@.len()); } }\n        let mut sealed = vec![0u8; plaintext.len() + TAGLEN];\n        let r = match cipher.encrypt_ad(authtext, plaintext, sealed.as_mut_slice(), Tracked(j), Ghost(send_place(j0, None, authtext@, plaintext@, message@.len())), Ghost(sending(c, s).key)) {\n            Ok(n) => if n > message.len() {\n                // it is not sent, so it does not count\n                let sent = cipher.nonce();\n                cipher.set_nonce(sent - 1);\n                proof { plain(j, call(sent_call(authtext@, plaintext@, message@.len()), Answer::Refused(Refusal::Input))); }\n                return Err(Error::Input);\n            } else {\n                message[..n].copy_from_slice(&sealed.as_slice()[..n]);\n                proof { assert(message@.take(n as int) =~= sealed@.take(n as int)); }\n                Ok(n)\n            },\n            Err(e) => Err(e),\n        };\n"),
        (T, "impl TransportState {\n    /// The two directions have the keys and the counts of the model.\n",
         "pub open spec fn sent_call(ad: Bytes, payload: Bytes, room: nat) -> Call { Call::Send { nonce: None, ad, payload, room } }\n\nimpl TransportState {\n    /// The two directions have the keys and the counts of the model.\n")], None),
    ("[review 2] a new function of the host's cipher is given the nonce before the message is encrypted", [
        (Y, "    /// Decrypt (with associated data) a given ciphertext.\n    ///\n    /// # Errors\n    /// Returns `Error::Decrypt` in the event that the decryption failed.\n    fn decrypt(",
         "    /// Encrypt one block of zeros under this nonce and throw it away, so that a cipher in hardware has loaded its key when\n    /// the message comes. By default this does nothing.\n    fn warm_up(&self, nonce: u64) {}\n\n    /// Decrypt (with associated data) a given ciphertext.\n    ///\n    /// # Errors\n    /// Returns `Error::Decrypt` in the event that the decryption failed.\n    fn decrypt("),
        (C, "        validate_nonce(self.n)?;\n        let ghost x = Seal",
         "        validate_nonce(self.n)?;\n        self.cipher.warm_up(self.n);\n        let ghost x = Seal")], "surface"),
    ("[review 2] the conversion to the transport phase does not ask whether the handshake is over, with its contract changed", [
        (T, "        ensures\n            match r {\n                Ok(t) => t.stands(j.setup(), j.state()) && t.made_of(handshake) && j.did(*old(j), call(Call::IntoTransport, Answer::Done)),\n                Err(e) => refusal(e) is Some && j.did(*old(j), call(Call::IntoTransport, Answer::Refused(refusal(e).unwrap()))),\n            },\n    {\n        TransportState::new(handshake, Tracked(j))\n    }\n",
         "        ensures r is Ok,\n    {\n        // whoever converts a handshake knows that it is over\n        let pub_len = handshake.pub_len();\n        let HandshakeState { cipherstates, params, rs, initiator, .. } = handshake;\n        Ok(TransportState { cipherstates, pattern: params.handshake.pattern, pub_len, rs, initiator })\n    }\n"),
        (H, "        TransportState::try_from(self, Tracked(j)) // [port, T6]\n",
         "        TransportState::new(self, Tracked(j)) // [port, T6]\n")], "in contracts"),
    ("[review 2] a new field has the transport keys after every message", [
        (H, "use super::constants::{MAXDHLEN, MAXMSGLEN, PSKLEN, TAGLEN};\n",
         "use super::constants::{MAXDHLEN, MAXHASHLEN, MAXMSGLEN, PSKLEN, TAGLEN};\n"),
        (H, "    pub message_patterns: MessagePatterns,\n    pub pattern_position: usize,\n}\n",
         "    pub message_patterns: MessagePatterns,\n    pub pattern_position: usize,\n    /// The transport keys, ready from the first message on.\n    pub next_keys: ([u8; MAXHASHLEN], [u8; MAXHASHLEN]),\n}\n"),
        (H, "            pattern_position: 0,\n        };\n",
         "            pattern_position: 0,\n            next_keys: ([0_u8; MAXHASHLEN], [0_u8; MAXHASHLEN]),\n        };\n"),
        (H, "        let ghost x = encrypt_and_hash(c, w.s, payload@);\n",
         "        let ghost x = encrypt_and_hash(c, w.s, payload@);\n        self.symmetricstate.split_raw(&mut self.next_keys.0, &mut self.next_keys.1, Ghost(c), Ghost(x));\n"),
        (H, "        proof { self.learned(y0, *old(self), c, s0, w.s, x); }\n",
         "        self.symmetricstate.split_raw(&mut self.next_keys.0, &mut self.next_keys.1, Ghost(c), Ghost(x));\n        proof { self.learned(y0, *old(self), c, s0, w.s, x); }\n"),
        (H, "            my_turn: self.my_turn, pattern_position: self.pattern_position, ..old\n        })\n    }\n\n    /// The other",
         "            my_turn: self.my_turn, pattern_position: self.pattern_position, next_keys: self.next_keys, ..old\n        })\n    }\n\n    /// The other")], "whole"),
    ("[review 2] a psk with no message to go with goes with the last one, with the view changed", [
        (PAT, "            (Some(h), HandshakeModifier::Psk(n)) => with_psk(h, n as nat),\n",
         "            (Some(h), HandshakeModifier::Psk(n)) => with_psk(h, last_place(h, n)),\n"),
        (PAT, "/// The pattern with these modifiers. `None`: there is no such pattern, or none that snow supports.\n",
         "/// A psk with no message to go with goes with the last one.\npub open spec fn last_place(h: Handshake, n: u8) -> nat { if n > h.messages.len() { h.messages.len() } else { n as nat } }\n\n/// The pattern with these modifiers. `None`: there is no such pattern, or none that snow supports.\n"),
        (PAT, "                HandshakeModifier::Psk(n) => match apply_psk_modifier(&mut patterns, n, Ghost(modified(p, mods.take(i as int)).unwrap())) { // [port, T4]\n",
         "                HandshakeModifier::Psk(n) => match { // [port, T4]\n                    // a psk with no message to go with goes with the last one\n                    let n = if usize::from(n) > patterns.2.len() { patterns.2.len() as u8 } else { n };\n                    apply_psk_modifier(&mut patterns, n, Ghost(modified(p, mods.take(i as int)).unwrap()))\n                } {\n"),
        (PAT, "        let n = mods.last()->Psk_0 as nat;\n",
         "        let n = last_place(modified(p, few).unwrap(), mods.last()->Psk_0);\n")], "whole"),
    ("[review 2] a new modifier has no effect, with the view changed", [
        (PAT, "    /// Modify the base pattern to its \"fallback\" form\n    Fallback,\n}\n",
         "    /// Modify the base pattern to its \"fallback\" form\n    Fallback,\n\n    /// Modify the base pattern to use Hybrid-Forward-Secrecy\n    Hfs,\n}\n"),
        (PAT, "            (Some(h), HandshakeModifier::Psk(n)) => with_psk(h, n as nat),\n",
         "            (Some(h), HandshakeModifier::Psk(n)) => with_psk(h, n as nat),\n            (Some(h), HandshakeModifier::Hfs) => Some(h),\n"),
        (PAT, "            (None, HandshakeModifier::Psk(_)) => if modified(p, mods) is None { Some(PatternProblem::InvalidPsk) } else { None },\n",
         "            (None, HandshakeModifier::Psk(_)) => if modified(p, mods) is None { Some(PatternProblem::InvalidPsk) } else { None },\n            (None, HandshakeModifier::Hfs) => None,\n"),
        (PAT, "                HandshakeModifier::Fallback => {\n                    proof {",
         "                HandshakeModifier::Hfs => {},\n                HandshakeModifier::Fallback => {\n                    proof {"),
        (PAT, "        let psks = choose|psks: Seq<nat>| #[trigger] patterned(p, psks) == modified(p, few);\n",
         "        let psks = choose|psks: Seq<nat>| #[trigger] patterned(p, psks) == modified(p, few);\n        if mods.last() is Hfs {\n            assert(patterned(p, psks) == modified(p, mods));\n            assert(has_psk(mods) == has_psk(few)) by {\n                if has_psk(mods) { let i = choose|i: int| 0 <= i < mods.len() && #[trigger] mods[i] is Psk; assert(few[i] is Psk); }\n                if has_psk(few) { let i = choose|i: int| 0 <= i < few.len() && #[trigger] few[i] is Psk; assert(mods[i] is Psk); }\n            }\n            return;\n        }\n")], "whole"),
    ("[review 2] a new field keeps every message that was refused, with the contract changed", [
        (H, "use vstd::string::StringSliceAdditionalSpecFns;\n",
         "use vstd::slice::slice_to_vec;\nuse vstd::string::StringSliceAdditionalSpecFns;\n"),
        (H, "    pub message_patterns: MessagePatterns,\n    pub pattern_position: usize,\n}\n",
         "    pub message_patterns: MessagePatterns,\n    pub pattern_position: usize,\n    /// The messages that were refused, for whoever looks into it.\n    pub refused: Vec<Vec<u8>>,\n}\n"),
        (H, "            pattern_position: 0,\n        };\n",
         "            pattern_position: 0,\n            refused: Vec::new(),\n        };\n"),
        (H, "                proof { j.whole(read_refusal(message@, payload@.len(), refusal(err).unwrap())); }\n",
         "                proof { j.whole(read_refusal(message@, payload@.len(), refusal(err).unwrap())); }\n                self.refused.push(slice_to_vec(message));\n                proof { reveal(HandshakeState::mid); }\n"),
        (H, "            my_turn: self.my_turn, pattern_position: self.pattern_position, ..old\n",
         "            my_turn: self.my_turn, pattern_position: self.pattern_position, refused: self.refused, ..old\n")], "whole"),
    ("[review 2] a message that is too short is waited for, for ever", [
        (H, "    /// The message's next token is \"e\". [port, T7] The arm of `_read_message`.\n    #[verifier::spinoff_prover]\n",
         "    /// The message's next token is \"e\". [port, T7] The arm of `_read_message`.\n    #[verifier::spinoff_prover]\n    #[verifier::exec_allows_no_decreases_clause]\n"),
        (H, "        proof { self.arrives(at, m, i, ptr@); y0.symmetricstate.shows(c, w.s); }\n        if ptr.len() < pub_len {\n            proof { self.misses(at, m, Error::Input); }\n            return Err(Error::Input);\n        }\n",
         "        proof { self.arrives(at, m, i, ptr@); y0.symmetricstate.shows(c, w.s); }\n        // the rest of the key is still on its way\n        while ptr.len() < pub_len {}\n")], "surface"),
    ("[review 2] the generator is asked for a random delay after a refusal", [
        (H, "                proof { j.whole(read_refusal(message@, payload@.len(), refusal(err).unwrap())); }\n",
         "                // wait for a random time, so that nobody learns anything from how long it took\n                let mut delay = [0_u8; 32];\n                proof { reveal(HandshakeState::mid); reveal(Journal::ready); }\n                let r = (*self.rng).try_fill_bytes(&mut delay, Tracked(&mut j.ledger));\n                let mut left = delay[0];\n                while left > 0\n                    decreases left,\n                {\n                    left -= 1;\n                }\n                proof {\n                    let d = if r is Ok { Draw::Pair(journal::pair_from(c, delay@)) } else { Draw::Failed };\n                    assert(j.ledger@ =~= journal::deeds(c, j.log@) + journal::drawn(c, d));\n                    let ev = read_refusal(message@, payload@.len(), refusal(err).unwrap());\n                    j.whole(Event { draw: d, ..ev });\n                }\n")], None),
    ("[review 2] after three messages that do not authenticate nothing is read any more", [
        (T, "    pub initiator: bool, // [port, T5]\n}\n",
         "    pub initiator: bool, // [port, T5]\n    /// The messages that did not authenticate.\n    pub failures: u8,\n}\n"),
        (T, "        Ok(TransportState { cipherstates, pattern, pub_len, rs, initiator })\n",
         "        Ok(TransportState { cipherstates, pattern, pub_len, rs, initiator, failures: 0 })\n"),
        (T, "            Err(StateProblem::OneWay.into())\n        } else {\n",
         "            Err(StateProblem::OneWay.into())\n        } else if self.failures >= 3 {\n            // somebody guesses: nothing more is read\n            proof { reveal(suite_ok); plain(j, call(got, Answer::Refused(Refusal::Decrypt))); }\n            Err(Error::Decrypt)\n        } else {\n"),
        (T, "            let r = cipher.decrypt_ad(authtext, plaintext, payload); // [port, T1]\n",
         "            let r = cipher.decrypt_ad(authtext, plaintext, payload); // [port, T1]\n            if let Err(Error::Decrypt) = &r { self.failures += 1; }\n")], "whole"),
    ("[review 2] 16 octets behind a payload in clear are set to zero", [
        (H, "                proof { self.read_done(y0, j, message@, payload@, res); self.still_settled(y0, *old(self), c, s, j.state()); }\n",
         "                proof { self.read_done(y0, j, message@, payload@, res); self.still_settled(y0, *old(self), c, s, j.state()); }\n                // no tag is left behind the payload\n                let ghost read = payload@;\n                let mut k = res;\n                while k < payload.len() && k - res < TAGLEN\n                    invariant\n                        res <= k <= payload@.len(), payload@.len() == read.len(), k - res <= TAGLEN,\n                        forall|i: int| 0 <= i < read.len() && !(res <= i < res + 16) ==> #[trigger] payload@[i] == read[i],\n                    decreases payload@.len() - k,\n                {\n                    payload[k] = 0;\n                    k += 1;\n                }\n                proof { assert(payload@.take(res as int) =~= read.take(res as int)); }\n")], None),
    ("[review 2] a DH() that fails is said to be a missing key", [
        (H, "                Err(e) => refusal(e) is Some && lacking(c, s, t) == refusal(e),\n",
         "                Err(e) => e == Error::State(StateProblem::MissingKeyMaterial) && lacking(c, s, t) is Some,\n"),
        (H, "        dh.inner.dh(&key.inner, &mut dh_out)?; // [port, T5]\n",
         "        if dh.inner.dh(&key.inner, &mut dh_out).is_err() { // [port, T5]\n            return Err(StateProblem::MissingKeyMaterial.into());\n        }\n"),
        (H, "                    self.dh(t, Ghost(c), Ghost(s))?;\n",
         "                    match self.dh(t, Ghost(c), Ghost(s)) {\n                        Ok(_) => {},\n                        Err(err) => {\n                            assert(lacking(c, s, ts[i as int]) == refusal(err));\n                            return Err(err);\n                        },\n                    }\n")], None),
    ("[review 2] an empty transport message is said to close the session, with a new error", [
        (ERR, "    OneWay,\n    Exhausted,\n}\n",
         "    OneWay,\n    Exhausted,\n    /// The other party has closed the session.\n    Closed,\n}\n"),
        (ERR, "        Error::Input => Some(Refusal::Input),\n",
         "        Error::State(StateProblem::Closed) => Some(Refusal::Decrypt),\n        Error::Input => Some(Refusal::Input),\n"),
        (T, "            let r = cipher.decrypt_ad(authtext, plaintext, payload); // [port, T1]\n",
         "            let r = match cipher.decrypt_ad(authtext, plaintext, payload) { // [port, T1]\n                // an empty message is how the other party says that it has finished\n                Err(Error::Decrypt) => if plaintext.len() == 0 { Err(StateProblem::Closed.into()) } else { Err(Error::Decrypt) },\n                r => r,\n            };\n            proof { if plaintext@.len() == 0 { assert(payload@ =~= old(payload)@); } }\n")], "whole"),
    ("[review 2] additional data beyond 65535 octets is dropped, with the contracts changed", [
        (T, "impl TransportState {\n    /// The two directions have the keys and the counts of the model.\n",
         "/// The additional data that a message can have.\npub open spec fn cut(ad: Bytes) -> Bytes { if ad.len() > 65535 { ad.take(65535) } else { ad } }\n\nimpl TransportState {\n    /// The two directions have the keys and the counts of the model.\n"),
        (T, "            j.last().call == (Call::Send { nonce: None, ad: authtext@, payload:",
         "            j.last().call == (Call::Send { nonce: None, ad: cut(authtext@), payload:"),
        (T, "            j.last().call == (Call::Receive { nonce: None, ad: authtext@, message:",
         "            j.last().call == (Call::Receive { nonce: None, ad: cut(authtext@), message:"),
        (T, "        let ghost sent = Call::Send {",
         "        let authtext = if authtext.len() > MAXMSGLEN { &authtext[..MAXMSGLEN] } else { authtext };\n        let ghost sent = Call::Send {"),
        (T, "        let ghost got = Call::Receive {",
         "        let authtext = if authtext.len() > MAXMSGLEN { &authtext[..MAXMSGLEN] } else { authtext };\n        let ghost got = Call::Receive {")], "whole"),
    ("[review 2] a transport message that does not authenticate is tried again under the next nonce", [
        (T, "            let r = cipher.decrypt_ad(authtext, plaintext, payload); // [port, T1]\n",
         "            let mut r = cipher.decrypt_ad(authtext, plaintext, payload); // [port, T1]\n            let n = cipher.nonce();\n            if r.is_err() && n < u64::MAX - 1 {\n                // a message may have been lost on the way: this is the one after it\n                cipher.set_nonce(n + 1);\n                r = cipher.decrypt_ad(authtext, plaintext, payload);\n                if r.is_err() { cipher.set_nonce(n); }\n            }\n")], None),
    ("[review 2] the builder asks for the pre-shared key first, with a new error", [
        (ERR, "    LocalPrivateKey,\n    RemotePublicKey,\n}\n",
         "    LocalPrivateKey,\n    RemotePublicKey,\n    /// A pre-shared key that the pattern uses.\n    PreSharedKey,\n}\n"),
        (B, "use super::params::patterns::{has_static, name_of, no_problem, with_psk_flag};\n",
         "use super::params::patterns::{has_psk, has_static, name_of, no_problem, with_psk_flag};\n"),
        (B, "        Error::Init(InitStage::GetRngImpl) => !resolver.has_rng(),\n",
         "        Error::Prereq(Prerequisite::PreSharedKey) => has_psk(params.handshake.modifiers.list@) && forall|i: int| 0 <= i < 10 ==> #[trigger] w.psks[i] is None,\n        Error::Init(InitStage::GetRngImpl) => !resolver.has_rng(),\n"),
        (B, "        let rng = self.resolver.resolve_rng().ok_or(InitStage::GetRngImpl)?;\n",
         "        if self.params.handshake.is_psk() {\n            let mut given = false;\n            let mut i = 0;\n            while i < 10\n                invariant\n                    i <= 10, self.psks@.len() == 10, !given ==> forall|k: int| 0 <= k < i ==> #[trigger] self.wishes().psks[k] is None,\n                    given ==> exists|k: int| 0 <= k < 10 && #[trigger] self.wishes().psks[k] is Some,\n                decreases 10 - i,\n            {\n                if self.psks[i].is_some() {\n                    given = true;\n                    proof { assert(self.wishes().psks[i as int] is Some); }\n                }\n                i += 1;\n            }\n            if !given {\n                return Err(Prerequisite::PreSharedKey.into());\n            }\n        }\n\n        let rng = self.resolver.resolve_rng().ok_or(InitStage::GetRngImpl)?;\n")], "whole"),
    # ---- and what the statements say since then ----
    ("the contract of read_message lets the buffer have anything behind the payload", [
        (H, "    &&& left_by_decrypt(r, out, before, left, due)\n    &&& match r {",
         "    match r {")], "in contracts"),
    ("after a Decrypt error the buffer has the chaining key, with the contract changed", [
        (H, "    &&& left_by_decrypt(r, out, before, left, due)\n    &&& match r {",
         "    &&& r is Ok ==> left_by_decrypt(r, out, before, left, due)\n    &&& match r {"),
        (H, "                proof { j.whole(read_refusal(message@, payload@.len(), refusal(err).unwrap())); }\n",
         "                proof { j.whole(read_refusal(message@, payload@.len(), refusal(err).unwrap())); }\n                if let Error::Decrypt = &err {\n                    // for whoever looks into it\n                    if message.len() >= 64 && payload.len() >= 64 { payload[..64].copy_from_slice(&self.symmetricstate.inner.ck); }\n                }\n")], "whole"),
    ("the host's cipher may leave anything where it decrypts", [
        (Y, "            out@ == (self.fns().left)(self.key(), nonce as nat, authtext@, ciphertext@, old(out)@),\n",
         "")], "in hosts"),
    ("the contract of the symmetric state says nothing of what is behind the hash", [
        (SY, "        &&& clean(self.inner.h@, n) && clean(self.inner.ck@, n) &&",
         "        &&& clean(self.inner.ck@, n) &&")], "in contracts"),
    ("the contract says nothing of what is behind a key of the other party", [
        (H, " && clean(t.inner@, if k is Some { n as int } else { 0 })\n",
         "\n")], "in contracts"),
    ("the contract of read_message lets the ephemeral key change", [
        (H, "self.unsplit_since(*old(self), old(j).setup(), old(j).state()), self.same_own(*old(self)),\n            r is Ok",
         "self.unsplit_since(*old(self), old(j).setup(), old(j).state()),\n            r is Ok")], "in contracts"),
    ("the contract of write_message lets the keys of the other party change", [
        (H, "self.same_others(*old(self), j.last().draw),\n            r is Ok",
         "r is Ok")], "in contracts"),
    ("the contract of a transport message lets a refusal change the object", [
        (T, "{ self.same_session(old) && (!done ==> self == old) }",
         "{ self.same_session(old) }")], "in contracts"),
    ("the contract of the conversion does not say what it takes over", [
        (T, " && self.rs == h.rs && self.initiator == h.initiator\n",
         " && self.initiator == h.initiator\n")], "in contracts"),
    ("the cipher state has one field more", [
        (C, "    pub n: u64, // [port, T5]\n    pub has_key: bool, // [port, T5]\n}\n",
         "    pub n: u64, // [port, T5]\n    pub has_key: bool, // [port, T5]\n    pub last: Option<[u8; CIPHERKEYLEN]>,\n}\n"),
        (C, "        Self { cipher, n: 0, has_key: false }\n",
         "        Self { cipher, n: 0, has_key: false, last: None }\n")], "whole"),
    ("there is one hash more to choose", [
        (PAR, "    /// The Blake3 hash function.\n    Blake3,\n",
         "    /// The Blake3 hash function.\n    Blake3,\n    /// The MD5 hash function.\n    MD5,\n")], "whole"),
    ("a function is added that gives the chaining key", [
        (H, "    /// Check whether it is our turn to send in the handshake state machine\n",
         "    /// The chaining key, for a key log.\n    pub fn chaining_key(&self) -> (r: &[u8; 64])\n        ensures r == &self.symmetricstate.inner.ck,\n    {\n        &self.symmetricstate.inner.ck\n    }\n\n    /// Check whether it is our turn to send in the handshake state machine\n")], "surface"),
    ("a loop has no end, and Verus is told to take it for granted", [
        (H, "                proof { reveal(HandshakeState::unread); }\n",
         "                #[verifier::assume_termination]\n                while message.len() < 32 {}\n                proof { reveal(HandshakeState::unread); }\n")], "surface"),
    ("each refusal is printed", [
        (H, "                proof { reveal(HandshakeState::unread); }\n",
         "                vstd::pervasive::print_u64(self.pattern_position as u64);\n                proof { reveal(HandshakeState::unread); }\n")], "surface"),
    ("something is done when the session is dropped, where Verus does not look", [
        (T, "use crate::protocol::Noise::session::*;\n\nverus! {\n",
         "use crate::protocol::Noise::session::*;\n\nimpl Drop for TransportState {\n    fn drop(&mut self) { std::process::exit(1) }\n}\n\nverus! {\n")], "surface"),
    ("a check is there only in a debug build", [
        (H, "        if target_len > message.len() || target_len > MAXMSGLEN {\n            proof { self.fails(at, *j, m, d, Error::Input); }\n",
         "        #[cfg(debug_assertions)]\n        if target_len > message.len() || target_len > MAXMSGLEN {\n            proof { self.fails(at, *j, m, d, Error::Input); }\n")], "surface"),
    ("a public function has no second statement", [
        (CON, "    let r = StatelessTransportState::try_from(h, Tracked(&mut *j));\n",
         "    let r = StatelessTransportState::new(h, Tracked(&mut *j));\n")], "surface"),
    # ---- the third review: 14 wrong ports; four of them were accepted before the contracts said more (spec-changes.md) ----
    ("[review 3] the nonce behind the last one is 0, with the contracts of the stateless phase changed", [
        (L, "j.last().call == (Call::Send { nonce: Some(nonce as nat), ad: Seq::empty(), payload: payload@,",
         "j.last().call == (Call::Send { nonce: Some((if nonce == u64::MAX { 0nat } else { nonce as nat })), ad: Seq::empty(), payload: payload@,"),
        (L, "j.last().call == (Call::Send { nonce: Some(nonce as nat), ad: authtext@, payload: plaintext@,",
         "j.last().call == (Call::Send { nonce: Some((if nonce == u64::MAX { 0nat } else { nonce as nat })), ad: authtext@, payload: plaintext@,"),
        (L, "        let ghost sent = Call::Send { nonce: Some(nonce as nat),",
         "        // 2^64-1 is reserved; the count goes on with 0\n        let nonce = if nonce == u64::MAX { 0 } else { nonce };\n        let ghost sent = Call::Send { nonce: Some(nonce as nat),")], "whole"),
    ("[review 3] the count stops before the end, and its nonce is used again, with the contract changed", [
        (C, "                    &&& self.n == old(self).n + 1 && at.then(*j, x)",
         "                    &&& self.n == (if old(self).n + 1 < maxnonce() { old(self).n + 1 } else { old(self).n as int }) && at.then(*j, x)"),
        (C, "Ghost(at), Ghost(x)); // [port, T1]\n\n        // We have validated this will not wrap around.\n        self.n += 1;\n",
         "Ghost(at), Ghost(x)); // [port, T1]\n\n        // Never reach the reserved nonce.\n        if self.n < u64::MAX - 1 {\n            self.n += 1;\n        }\n")], "whole"),
    ("[review 3] the counts of the transport phase begin with the number of handshake messages, with the contract changed", [
        (T, "        let HandshakeState { cipherstates, params, rs, initiator, .. } = handshake;",
         "        let HandshakeState { mut cipherstates, params, rs, initiator, pattern_position, .. } = handshake;\n        // the messages of the handshake are counted too\n        cipherstates.0.set_nonce(pattern_position as u64);\n        cipherstates.1.set_nonce(pattern_position as u64);"),
        (T, "        self.cipherstates == h.cipherstates && self.pattern == h.params.handshake.pattern",
         "        self.cipherstates.0.cipher == h.cipherstates.0.cipher && self.cipherstates.1.cipher == h.cipherstates.1.cipher && self.pattern == h.params.handshake.pattern")], "whole"),
    ("[review 3] a rekey of a direction that was not used is left out, with the contract changed", [
        (T, "        ensures self.stands(j.setup(), j.state()), self.same_session(*old(self)), j.did(*old(j), rekey_call(true)),\n    {\n        let ghost j0 = *j;",
         "        ensures\n            self.stands(j.setup(), j.state()), self.same_session(*old(self)),\n            if sending(old(j).setup(), old(j).state()).n == 0 { *j == *old(j) && *self == *old(self) } else { j.did(*old(j), rekey_call(true)) },\n    {\n        // nothing was sent under this key yet\n        if self.sending_nonce() == 0 {\n            return;\n        }\n        let ghost j0 = *j;")], "whole"),
    ("[review 3] a new base of the protocol name has no effect", [
        (PAR, "    /// Ole' faithful.\n    Noise,\n",
         "    /// Ole' faithful.\n    Noise,\n    /// `NoisePSK`: the pre-shared key is mixed in before the first message.\n    NoisePSK,\n")], "whole"),
    ("[review 3] the object names another suite than the one it uses, with the contracts changed", [
        (H, "use super::params::{DhToken, HandshakeTokens, MessagePatterns, NoiseParams, Token};",
         "use super::params::{CipherChoice, DHChoice, DhToken, HandshakeTokens, HashChoice, MessagePatterns, NoiseParams, Token};"),
        (H, "            initiator,\n            params,\n            psks: *psks,",
         "            initiator,\n            params: NoiseParams { dh: DHChoice::Curve25519, cipher: CipherChoice::ChaChaPoly, hash: HashChoice::SHA256, ..params },\n            psks: *psks,"),
        (H, "                    &&& params.handshake.chosen() is Some && can_start(old(j).setup()) && h.params == params\n",
         "                    &&& params.handshake.chosen() is Some && can_start(old(j).setup())\n"),
        (B, " && j.setup() == self.setup(initiator) && h.params == self.params\n",
         " && j.setup() == self.setup(initiator)\n")], "whole"),
    ("[review 3] a prologue beyond 65535 octets is cut, with the view changed", [
        (B, "        prologue: match w.prologue { Some(b) => b, None => Seq::empty() },",
         "        prologue: match w.prologue { Some(b) => if b.len() > 65535 { b.take(65535) } else { b }, None => Seq::empty() },"),
        (B, "        let prologue = match self.plog { Some(plog) => plog, None => &none }; // [port, T4]",
         "        let prologue: &[u8] = match self.plog { Some(plog) => if plog.len() > 65535 { &plog[..65535] } else { plog }, None => &none }; // [port, T4]")], "whole"),
    ("[review 3] the static key that is sent is dropped if another was given", [
        (H, "        match self.symmetricstate.decrypt_and_mix_hash(data, &mut self.rs.inner[..pub_len], Ghost(c), Ghost(n0)) { // [port, T4, T5]",
         "        let mut got = [0_u8; MAXDHLEN];\n        match self.symmetricstate.decrypt_and_mix_hash(data, &mut got[..pub_len], Ghost(c), Ghost(n0)) { // [port, T4, T5]"),
        (H, "        self.rs.enable();\n        proof {\n            let n = m.at(i + 1).s;",
         "        // the application said who the other party is\n        if !self.rs.is_on() {\n            self.rs.inner = got;\n        }\n        self.rs.enable();\n        proof {\n            let n = m.at(i + 1).s;")], "whole"),
    ("[review 3] the payload is decrypted into the buffer after a static key that does not authenticate, with the contracts changed", [
        (H, "    fn read_s<'a>(&mut self, ptr: &'a [u8], pub_len: usize, Ghost(at)",
         "    fn read_s<'a>(&mut self, ptr: &'a [u8], pub_len: usize, last: bool, payload: &mut [u8], Ghost(at)"),
        (H, "m.ts()[i] is S,\n        ensures self.read_on(*old(self), at, m, i, r), r matches Ok(x) ==> x@.len() <= ptr@.len(),",
         "m.ts()[i] is S,\n            0 <= i, last == (i + 1 == m.ts().len()), ptr@.len() <= m.message.len(), ptr@ == m.at(i).text, m.stage(i),\n        ensures\n            self.read_on(*old(self), at, m, i, r), r matches Ok(x) ==> x@.len() <= ptr@.len(), r is Ok ==> payload@ == old(payload)@, payload@.len() == old(payload)@.len(),\n            r matches Err(e) ==> left_by_read(Err(e), m.message, payload@, old(payload)@, left_of_message(m.c(), m.s(), m.message, old(payload)@), true),"),
        (H, "                proof { y0.symmetricstate.same(c, w.s, n0); self.spoilt(y0, at, c, s0, n0); self.misses(at, m, err); }\n                return Err(err);",
         "                proof { y0.symmetricstate.same(c, w.s, n0); self.spoilt(y0, at, c, s0, n0); self.misses(at, m, err); }\n                if last && self.symmetricstate.has_key() {\n                    // go on to the payload, so that the time does not show which of the two failed\n                    let ghost before = payload@;\n                    proof { m.token(i); self.symmetricstate.shows(c, n0); }\n                    let ghost x = decrypt_and_hash(n0, data@);\n                    self.symmetricstate.mix_hash(data, Ghost(c), Ghost(n0.hashed));\n                    proof { reveal(SymmetricState::stands); }\n                    let n = self.symmetricstate.cipherstate.nonce();\n                    self.symmetricstate.cipherstate.set_nonce(n + 1);\n                    proof {\n                        assert(self.symmetricstate.stands(c, x));\n                        let ts = m.ts();\n                        reveal(Reading::at);\n                        assert(ts.take(i + 1) =~= ts);\n                        read_next(c, Walk { s: m.s(), text: m.message }, ts, i);\n                        assert(read_tokens(c, Walk { s: m.s(), text: m.message }, ts) == read_token(c, w, ts[i]));\n                    }\n                    let _ = self.symmetricstate.decrypt_and_mix_hash(rest, payload, Ghost(c), Ghost(x));\n                    proof {\n                        let l = read_token(c, w, m.ts()[i]);\n                        assert(l.text =~= rest@);\n                        assert(l.s.hashed =~= x.hashed && l.s.mixed == x.mixed && l.s.n == x.n);\n                        assert(left_of_message(c, m.s(), m.message, before) == left_of_text(c, x, rest@, before));\n                        reveal(HandshakeState::unread); reveal(HandshakeState::kept);\n                    }\n                }\n                return Err(err);"),
        (H, "                    ptr = self.read_s(ptr, pub_len, Ghost(*old(self)), Ghost(m), Ghost(i as int))?; // [port, T7]",
         "                    let last_token = i + 1 == self.message_patterns[self.pattern_position].len();\n                    ptr = self.read_s(ptr, pub_len, last_token, payload, Ghost(*old(self)), Ghost(m), Ghost(i as int))?; // [port, T7]"),
        (H, "    let w = read_tokens(c, Walk { s, text: message }, present(c, s));\n    &&& !my_turn(c, s) && !finished(c, s) && message.len() <= maxmsglen() && read_fault(c, Walk { s, text: message }, present(c, s)) is None\n    &&& keyed(w.s) && roomy(w.text, before)\n",
         "    true\n")], "in contracts"),
    ("[review 3] the ephemeral key is written into the buffer out of turn, with the contract changed", [
        (H, "        if !self.my_turn {\n            proof { m.not_now(Refusal::NotTurnToWrite);",
         "        if !self.my_turn {\n            // the ephemeral key is known already: it goes to the front of the buffer\n            if self.fixed_ephemeral && self.pattern_position < self.message_patterns.len() && self.message_patterns[self.pattern_position].len() > 0 {\n                proof {\n                    self.opens(c, s0, s0, ts);\n                    assert(ts[0] == token(self.message_patterns@[s0.pos as int]@[0]));\n                }\n                if let Token::E = self.message_patterns[self.pattern_position][0] {\n                    let pubkey = self.e.inner.pubkey();\n                    if pubkey.len() <= message.len() {\n                        message[..pubkey.len()].copy_from_slice(pubkey);\n                        proof {\n                            reveal(Writing::at);\n                            let w0 = Walk { s: s0, text: Seq::empty() };\n                            let e = ephemeral(c, Draw::Not);\n                            assert(ts.take(0) =~= Seq::empty());\n                            write_next(c, w0, ts, e, 0);\n                            assert(write_tokens(c, w0, ts.take(0), e) == w0);\n                            assert(m.at(1, Draw::Not).text =~= pubkey@);\n                            assert(message@ =~= m.at(1, Draw::Not).text + m.before.skip(m.at(1, Draw::Not).text.len() as int));\n                        }\n                    }\n                }\n            }\n            proof { m.not_now(Refusal::NotTurnToWrite);"),
        (P + "write_proof.rs", "        k == 0 || my_turn(self.c(), self.s()) && !finished(self.c(), self.s())\n            && write_fault(self.c(), Walk { s: self.s(), text: Seq::empty() }, self.ts().take(k), ephemeral(self.c(), d)) is None\n",
         "        true\n")], "whole"),
    ("[review 3] a pre-shared key for a place that is too high takes the last one, with the contract changed", [
        (H, "j.last().call == (Call::SetPsk { at: location as nat, psk: key@ }),",
         "j.last().call == (Call::SetPsk { at: (if location < 10 { location as nat } else { 9 }), psk: key@ }),"),
        (H, "        if key.len() != PSKLEN || self.psks.len() <= location {",
         "        // a place that is too high is the last one\n        let location = if location < self.psks.len() { location } else { self.psks.len() - 1 };\n        if key.len() != PSKLEN {")], "whole"),
    ("[review 3] a message is said not to authenticate when the nonces are used up, with the contract changed", [
        (C, "                            Error::Decrypt => match plain { Some(p) => p.len() > out@.len(), None => true },\n                            Error::State(StateProblem::Exhausted) => old(self).n == maxnonce(),\n                            _ => false,\n                        }\n                    },\n                }\n            }),\n    {\n        if (ciphertext.len() < TAGLEN) || out.len() < (ciphertext.len() - TAGLEN) {",
         "                            Error::Decrypt => old(self).n == maxnonce() || match plain { Some(p) => p.len() > out@.len(), None => true },\n                            _ => false,\n                        }\n                    },\n                }\n            }),\n    {\n        // nothing can authenticate under the reserved nonce\n        if (ciphertext.len() < TAGLEN) || out.len() < (ciphertext.len() - TAGLEN) || (self.has_key && self.n == u64::MAX) {")], "whole"),
    ("[review 3] the nonce that was received last is given as the next one, with the contract changed", [
        (T, "        ensures forall|c: Setup, s: State| #[trigger] self.stands(c, s) ==> r == receiving(c, s).n,\n    {\n        if self.initiator {\n            self.cipherstates.1.nonce()\n        } else {\n            self.cipherstates.0.nonce()\n        }",
         "        ensures forall|c: Setup, s: State| #[trigger] self.stands(c, s) ==> r == (if receiving(c, s).n > 0 { receiving(c, s).n - 1 } else { 0 }),\n    {\n        // the nonce of the message that was received last\n        let next = if self.initiator {\n            self.cipherstates.1.nonce()\n        } else {\n            self.cipherstates.0.nonce()\n        };\n        if next > 0 { next - 1 } else { 0 }")], "whole"),
    ("[review 3] a transport message that is refused wipes the buffer, with the contract changed", [
        (H, "    &&& left_by_decrypt(r, out, before, left, due)\n    &&& match r { Ok(n) => rest_kept(out, before, n + 16), Err(_) => rest_kept(out, before, message.len() as int) }",
         "    ||| left_by_decrypt(r, out, before, left, due) && match r { Ok(n) => rest_kept(out, before, n + 16), Err(_) => rest_kept(out, before, message.len() as int) }\n    ||| r is Err && out.len() == before.len() && clean(out, 0)"),
        (T, "                else { plain(j, call(got, Answer::Refused(refusal(r->Err_0).unwrap()))); }\n            }\n            r",
         "                else { plain(j, call(got, Answer::Refused(refusal(r->Err_0).unwrap()))); }\n            }\n            if r.is_err() {\n                // leave nothing of a message that is refused\n                let mut i = 0;\n                while i < payload.len()\n                    invariant i <= payload@.len(), payload@.len() == old(payload)@.len(), forall|k: int| 0 <= k < i ==> #[trigger] payload@[k] == 0u8,\n                    decreases payload@.len() - i,\n                {\n                    payload[i] = 0;\n                    i += 1;\n                }\n            }\n            r")], "whole"),
    # ---- and what the statements say since then ----
    ("a message is refused out of turn for a payload that is too long", [
        (H, "        if !self.my_turn {\n            proof { m.not_now(Refusal::NotTurnToWrite);",
         "        if !self.my_turn {\n            // it could not be sent in any case\n            if self.pattern_position < self.message_patterns.len() && payload.len() > message.len() {\n                proof {\n                    reveal(Writing::refused);\n                    write_cannot(c, s0, payload@, message@.len(), Draw::Not, Refusal::Input);\n                    self.fails(*self, *j, m, Draw::Not, Error::Input);\n                }\n                return Err(Error::Input);\n            }\n            proof { m.not_now(Refusal::NotTurnToWrite);")], None),
    ("a message is refused in the own turn because it is too short", [
        (H, "        let checkpoint = self.checkpoint();\n        match self._read_message(",
         """        let checkpoint = self.checkpoint();
        // no message that begins with a key can be this short
        if self.my_turn && self.pattern_position < self.message_patterns.len() && self.message_patterns[self.pattern_position].len() > 0 {
            if let Token::E = self.message_patterns[self.pattern_position][0] {
                if message.len() < self.e.inner.pub_len() {
                    proof { j.whole(read_refusal(message@, payload@.len(), Refusal::Input)); }
                    return Err(Error::Input);
                }
            }
        }
        match self._read_message(""")], None),
    ("who may not send is told that the payload is too long", [
        (T, "        if !self.initiator && self.pattern.is_oneway() {\n            proof { plain(j, call(sent, Answer::Refused(Refusal::OneWay))); }\n            return Err(StateProblem::OneWay.into());\n        } else if plaintext.len() + TAGLEN > MAXMSGLEN || plaintext.len() + TAGLEN > message.len() {\n            proof { plain(j, call(sent, Answer::Refused(Refusal::Input))); }\n            return Err(Error::Input);\n        }\n",
         "        if plaintext.len() + TAGLEN > MAXMSGLEN || plaintext.len() + TAGLEN > message.len() {\n            proof { plain(j, call(sent, Answer::Refused(Refusal::Input))); }\n            return Err(Error::Input);\n        } else if !self.initiator && self.pattern.is_oneway() {\n            proof { plain(j, call(sent, Answer::Refused(Refusal::OneWay))); }\n            return Err(StateProblem::OneWay.into());\n        }\n")], None),
    ("who may not receive is told that the message does not authenticate", [
        (L, "            proof { plain(j, call(got, Answer::Refused(Refusal::OneWay))); }\n            Err(StateProblem::OneWay.into())\n",
         "            if ciphertext.len() < TAGLEN {\n                proof { reveal(suite_ok); plain(j, call(got, Answer::Refused(Refusal::Decrypt))); }\n                return Err(Error::Decrypt);\n            }\n            proof { plain(j, call(got, Answer::Refused(Refusal::OneWay))); }\n            Err(StateProblem::OneWay.into())\n")], None),
    ("the contract of read_message does not say when the buffer is left alone", [
        (H, "    let w = read_tokens(c, Walk { s, text: message }, present(c, s));\n    &&& !my_turn(c, s) && !finished(c, s) && message.len() <= maxmsglen() && read_fault(c, Walk { s, text: message }, present(c, s)) is None\n    &&& keyed(w.s) && roomy(w.text, before)\n",
         "    true\n")], "in contracts"),
    ("the contract of a transport message does not say when the buffer is left alone", [
        (P + "transport_proof.rs", "    !(c.pattern.oneway && c.initiator) && message.len() <= maxmsglen() && nonce_of(receiving(c, s), nonce) < maxnonce() && roomy(message, before)\n",
         "    true\n")], "in contracts"),
    ("a transport message is decrypted under the reserved nonce, into the buffer", [
        (C, "        validate_nonce(self.n)?;\n        let len = self.cipher.decrypt(",
         "        if let Err(e) = validate_nonce(self.n) {\n            let _ = self.cipher.decrypt(self.n, authtext, ciphertext, out);\n            return Err(e);\n        }\n        let len = self.cipher.decrypt(")], None),
    ("the contract of write_message does not say when the buffer is left alone", [
        (P + "write_proof.rs", "        k == 0 || my_turn(self.c(), self.s()) && !finished(self.c(), self.s())\n            && write_fault(self.c(), Walk { s: self.s(), text: Seq::empty() }, self.ts().take(k), ephemeral(self.c(), d)) is None\n",
         "        true\n")], "in contracts"),
    ("the contract of write_message lets the generator change when nothing is drawn", [
        (H, " && (d is Not ==> self.rng == old.rng && self.e.inner == old.e.inner)\n", "\n")], "in contracts"),
    ("the contract of the transport phase does not say how long a public key is", [
        (T, "        &&& self.pub_len == c.suite.dh.publen && knows(", "        &&& knows(")], "in contracts"),
    ("the contract of the stateless phase says nothing of the other party's key", [
        (L, "        &&& self.pub_len == c.suite.dh.publen && knows(self.rs, s.rs, c.suite.dh.publen)\n",
         "        &&& self.pub_len == c.suite.dh.publen\n")], "in contracts"),
    ("the contract of a cipher state does not say what it counted", [
        (C, " && self.cipher.key() == key_octets(c.suite, c.name, k) && self.n == n\n",
         " && self.cipher.key() == key_octets(c.suite, c.name, k)\n")], "in contracts"),
    ("the claim does not say which error the builder gives for a choice", [
        (D, "(None, Outcome::NotBuilt(e)) => untouched(resolver, j) && declined(choices) == Some(e),\n",
         "(None, Outcome::NotBuilt(e)) => untouched(resolver, j) && declined(choices) is Some,\n")], "in published"),
    ("the claim takes the last error of the builder for the first", [
        (D, "            (x, _, _) => x,\n",
         "            (x, _, Choice::Psk(i, _)) if i >= 10 => Some(Error::Init(InitStage::ValidatePskPosition)),\n            (x, _, _) => x,\n")], "in published"),
    ("a new type of the port is named nowhere", [
        (P + "utils.rs", "verus! {\n",
         "verus! {\n\n/// How many messages were read.\npub struct Counted { pub messages: u64 }\n")], "surface"),
    ("a new field of the builder is named nowhere", [
        (B, "    pub plog: Option<&'builder [u8]>, // [port, T5]\n",
         "    pub plog: Option<&'builder [u8]>, // [port, T5]\n    /// Whether keys that are given twice are said to be wrong.\n    pub strict: bool,\n"),
        (B, "plog: None,", "plog: None, strict: true,")], "surface"),
    ("a constant of the port has another value", [
        (P + "constants.rs", "pub const MAXBLOCKLEN: usize = 128;", "pub const MAXBLOCKLEN: usize = 256;")], "surface"),
    # ---- what a call leaves in the buffer ----
    ("an octet behind a message is written over", [
        (C, "        // We have validated this will not wrap around.\n        self.n += 1;\n\n        Ok(len)\n    }\n\n    pub fn decrypt_ad", "        // We have validated this will not wrap around.\n        self.n += 1;\n        if len < out.len() { out[len] = 0; }\n\n        Ok(len)\n    }\n\n    pub fn decrypt_ad")], None),
    ("a message that is too long leaves its trace in the buffer", [
        (T, "        if plaintext.len() > MAXMSGLEN {\n            proof { plain(j, call(got, Answer::Refused(Refusal::Input))); }\n", "        if plaintext.len() > MAXMSGLEN {\n            if payload.len() > 0 { payload[0] = 0; }\n            proof { plain(j, call(got, Answer::Refused(Refusal::Input))); }\n")], None),
    ("the contract of write_message says nothing of what is behind the message", [
        (H, "                Ok(n) => rest_kept(message@, old(message)@, n as int),\n", "                Ok(n) => true,\n")], "in contracts"),
    ("the contract of read_message says nothing of the buffer", [
        (H, "            left_by_read(r, message@, payload@, old(payload)@, left_of_message(old(j).setup(), old(j).state(), message@, old(payload)@),\n                payload_due(old(j).setup(), old(j).state(), message@, old(payload)@)),\n    {\n        hide(HandshakeState::stands);\n        let ghost c = j.setup();\n", "    {\n        hide(HandshakeState::stands);\n        let ghost c = j.setup();\n")], "in contracts"),
    # ---- the calls of the top theorem (surface/top.txt) ----
    ("the refinement theorem is not called", [
        (X, "    theorem_log_refines::<P>(j.log@, c);\n", "")], None),
    ("the safety theorem is not called", [
        (X, "    theorem_noise_safe(c, tr);\n", "")], None),
    ("the theorem is not applied to the session that ran", [
        (X, "        if o is Ran { ran_safely(resolver, params, given, initiator, asked, j, o); }\n", "")], None),
    # ---- nothing is proved from a contradiction ----
    ("false at the end of the theorem", [
        (X, "        if o is Ran { ran_safely(resolver, params, given, initiator, asked, j, o); }\n", "        if o is Ran { ran_safely(resolver, params, given, initiator, asked, j, o); }\n        assert(false);\n")], None),
    ("false at the end of a session that ran", [
        (X, "        if o is Ran { ran_safely(resolver, params, given, initiator, asked, j, o); }\n", "        if o is Ran { ran_safely(resolver, params, given, initiator, asked, j, o); assert(false); }\n")], None),
    ("false at the end of the model's theorem", [
        (N + "safety.rs", "    } by { holds_safe(c, tr[i]); }\n", "    } by { holds_safe(c, tr[i]); }\n    assert(false);\n")], None),
    # Wrong ports of the fourth review of 2026-12-26 (docs/ghost-log/snow/spec-changes.md). Seven were accepted, and are not any more.
    ("[review 4] a key pair is drawn out of turn", [
        (H, "        if !self.my_turn {\n            proof { m.not_now(Refusal::NotTurnToWrite);",
         """        if !self.my_turn {
            // have a key pair ready by the time it is this party's turn
            if !self.fixed_ephemeral && !self.e.is_on() {
                let ghost y0 = *self;
                proof { reveal(HandshakeState::mid); assert(s0.e is None); }
                let drawn = journal::draw(&mut self.e.inner, &mut *self.rng, Tracked(j));
                proof {
                    let d = if drawn is Ok { Draw::Pair(self.e.inner.pair()) } else { Draw::Failed };
                    self.drew(y0, y0, s0);
                    m.untouched(d);
                    write_cannot(c, s0, m.payload, m.room, d, Refusal::NotTurnToWrite);
                    reveal(Writing::refused);
                    self.fails(y0, *j, m, d, Error::State(StateProblem::NotTurnToWrite));
                }
                return Err(StateProblem::NotTurnToWrite.into());
            }
            proof { m.not_now(Refusal::NotTurnToWrite);"""),
    ], "whole"),
    ("[review 4] REKEY starts the count again, with the contracts changed", [
        (C, """        ensures at.then(*j, rekey_seal(k)), self.holds(old(j).setup(), Key::Rekeyed(Box::new(k)), old(self).n as nat),
    {
        journal::rekey(&mut self.cipher, Tracked(j), Ghost(at), Ghost(k)); // [port, T1]
""",
         """        ensures at.then(*j, rekey_seal(k)), self.holds(old(j).setup(), Key::Rekeyed(Box::new(k)), 0),
    {
        journal::rekey(&mut self.cipher, Tracked(j), Ghost(at), Ghost(k)); // [port, T1]
        // a new key starts with a new count
        self.n = 0;
"""),
        (C, "self.0.holds(old(j).setup(), Key::Rekeyed(Box::new(k)), old(self).0.n as nat)",
         "self.0.holds(old(j).setup(), Key::Rekeyed(Box::new(k)), 0)"),
        (C, "self.1.holds(old(j).setup(), Key::Rekeyed(Box::new(k)), old(self).1.n as nat)",
         "self.1.holds(old(j).setup(), Key::Rekeyed(Box::new(k)), 0)"),
    ], "whole"),
    ("[review 4] one key that is given is used in both directions, with the contract changed", [
        (L, """            installs(*j, *old(j), match initiator { Some(k) => Some(k@), None => None }, match responder { Some(k) => Some(k@), None => None }),
    {
""",
         """            installs(*j, *old(j), match (initiator, responder) { (Some(k), _) => Some(k@), (None, Some(k)) => Some(k@), _ => None },
                match (initiator, responder) { (_, Some(k)) => Some(k@), (Some(k), None) => Some(k@), _ => None }),
    {
        // a key that is given for one direction only is the key of the session
        let (initiator, responder) = match (initiator, responder) {
            (Some(k), None) => (Some(k), Some(k)),
            (None, Some(k)) => (Some(k), Some(k)),
            (a, b) => (a, b),
        };
"""),
    ], "whole"),
    ("[review 4] an empty payload is not sent in the stateless phase", [
        (L, """            return Err(StateProblem::OneWay.into());
        } else if plaintext.len() + TAGLEN > MAXMSGLEN || plaintext.len() + TAGLEN > message.len() {
""",
         """            return Err(StateProblem::OneWay.into());
        } else if plaintext.len() == 0 && authtext.len() == 0 {
            // there is nothing to send
            proof { assert(message@.take(0) =~= Seq::empty()); plain(j, call(sent, Answer::Octets(message@.take(0)))); }
            return Ok(0);
        } else if plaintext.len() + TAGLEN > MAXMSGLEN || plaintext.len() + TAGLEN > message.len() {
"""),
    ], "whole"),
    ("[review 4] psk0 is mixed in behind the first token", [
        (PAT, """    if n == 0 {
        tokens.insert(0, Token::Psk(n));
""",
         """    if n == 0 {
        // the ephemeral key goes first
        let place = if tokens.len() > 0 { 1 } else { 0 };
        tokens.insert(place, Token::Psk(n));
"""),
    ], "whole"),
    ("[review 4] only an early psk makes a PSK handshake, with the view changed", [
        (PAT, "pub open spec fn has_psk(mods: Seq<HandshakeModifier>) -> bool { exists|i: int| 0 <= i < mods.len() && #[trigger] mods[i] is Psk }",
         """pub open spec fn has_psk(mods: Seq<HandshakeModifier>) -> bool { exists|i: int| 0 <= i < mods.len() && early(#[trigger] mods[i]) }

/// A psk of the first message.
pub open spec fn early(m: HandshakeModifier) -> bool { m matches HandshakeModifier::Psk(n) && n <= 1 }"""),
        (PAT, "forall|k: int| 0 <= k < i ==> !(#[trigger] self.modifiers.list@[k] is Psk),",
         "forall|k: int| 0 <= k < i ==> !early(#[trigger] self.modifiers.list@[k]),"),
        (PAT, """            if let HandshakeModifier::Psk(_) = self.modifiers.list[i] { // [port, T2]
                return true;
""",
         """            if let HandshakeModifier::Psk(n) = self.modifiers.list[i] { // [port, T2]
                if n <= 1 { assert(early(self.modifiers.list@[i as int])); return true; }
"""),
    ], "whole"),
    ("[review 4] the handshake is finished when this party has nothing more to write, with the contract changed", [
        (H, """        ensures forall|c: Setup, s: State| #[trigger] self.stands(c, s) ==> r == finished(c, s),
    {
        proof { reveal(HandshakeState::mid); }
        self.pattern_position == self.message_patterns.len()
""",
         """        ensures forall|c: Setup, s: State| #[trigger] self.stands(c, s) ==> r == (finished(c, s) || !my_turn(c, s) && s.pos + 1 == c.pattern.messages.len()),
    {
        proof { reveal(HandshakeState::mid); }
        // this party has nothing more to write
        self.pattern_position >= self.message_patterns.len() || !self.my_turn && self.pattern_position == self.message_patterns.len() - 1
"""),
        (T, "        if !handshake.is_handshake_finished() {\n",
         "        if handshake.pattern_position < handshake.message_patterns.len() {\n"),
        (L, "        if !handshake.is_handshake_finished() {\n",
         "        if handshake.pattern_position < handshake.message_patterns.len() {\n"),
    ], "whole"),
    ("[review 4] the other party's key is dropped if the pattern sends one, with the view changed", [
        (B, "        rs: w.rs,\n",
         "        rs: if (if initiator { base(name_of(params.handshake.pattern)).pre_responder } else { base(name_of(params.handshake.pattern)).pre_initiator }).len() > 0 { w.rs } else { None },\n"),
        (B, "        let rs = match self.rs {\n",
         """        // a pattern that sends the key does not need it
        let given = if self.params.handshake.pattern.need_known_remote_pubkey(initiator) { self.rs } else { None };
        let rs = match given {
"""),
    ], "whole"),
    ("[review 4] Split() although the last payload does not authenticate", [
        (H, """                proof { self.spoilt(y0, *old(self), c, s0, w.s); self.misses(*old(self), m, err); }
                return Err(err);
""",
         """                proof { self.spoilt(y0, *old(self), c, s0, w.s); self.misses(*old(self), m, err); }
                // the two keys do not depend on the payload
                if last {
                    self.symmetricstate.split(&mut self.cipherstates.0, &mut self.cipherstates.1, Ghost(c), Ghost(w.s));
                }
                return Err(err);
"""),
    ], "whole"),
    ("[review 4] after Split() the hash object keeps the chaining key", [
        (SY, """        child1.set(&cipher_keys.0, 0);
        child2.set(&cipher_keys.1, 0);
""",
         """        child1.set(&cipher_keys.0, 0);
        child2.set(&cipher_keys.1, 0);
        // ready for an additional key later
        let hash_len = self.hasher.hash_len();
        self.hasher.reset();
        self.hasher.input(&self.inner.ck[..hash_len]);
"""),
    ], "whole"),
    ("[review 4] a short pre-shared key is filled up with zeros, with the contract changed", [
        (H, "            self.stands(j.setup(), j.state()), j.did(*old(j), j.last()), j.last().call == (Call::SetPsk { at: location as nat, psk: key@ }),\n",
         """            self.stands(j.setup(), j.state()), j.did(*old(j), j.last()),
            j.last().call == (Call::SetPsk { at: location as nat, psk: if key@.len() < 32 && r is Ok { key@ + Seq::new((32 - key@.len()) as nat, |i: int| 0u8) } else { key@ } }),
"""),
        (H, "        if key.len() != PSKLEN || self.psks.len() <= location {\n",
         "        if key.len() > PSKLEN || self.psks.len() <= location {\n"),
        (H, "        new_psk.copy_from_slice(key);\n",
         """        new_psk[..key.len()].copy_from_slice(key);
        let ghost full = if key@.len() < 32 { key@ + Seq::new((32 - key@.len()) as nat, |i: int| 0u8) } else { key@ };
"""),
        (H, "        proof { assert(new_psk@ =~= key@); self.placed",
         "        proof { assert(new_psk@ =~= full); self.placed"),
    ], "whole"),
    ("[review 4] the other party's ephemeral key is given as its static key, with the contract changed", [
        (H, """        ensures match r { Some(k) => s.rs == Some(k@), None => s.rs is None },
    {
        proof { reveal(HandshakeState::mid); }
        match self.rs.get() { // [port, T4]
            Some(rs) => Some(&rs[..self.s.inner.pub_len()]), // [port, T5]
            None => None,
""",
         """        ensures match r { Some(k) => s.rs == Some(k@) || s.rs is None && s.re == Some(k@), None => s.rs is None && s.re is None },
    {
        proof { reveal(HandshakeState::mid); }
        match self.rs.get() { // [port, T4]
            Some(rs) => Some(&rs[..self.s.inner.pub_len()]), // [port, T5]
            // the key that is known of the other party
            None => match self.re.get() { Some(re) => Some(&re[..self.s.inner.pub_len()]), None => None },
"""),
    ], "whole"),
    ("[review 4] after the end the error is that it is not the turn", [
        (H, """            proof { m.not_now(Refusal::HandshakeAlreadyFinished); self.fails(*self, *j, m, Draw::Not, Error::State(StateProblem::HandshakeAlreadyFinished)); }
            return Err(StateProblem::HandshakeAlreadyFinished.into());
""",
         """            // no message is left, so it is nobody's turn
            proof { m.not_now(Refusal::NotTurnToWrite); self.fails(*self, *j, m, Draw::Not, Error::State(StateProblem::NotTurnToWrite)); }
            return Err(StateProblem::NotTurnToWrite.into());
"""),
    ], "whole"),
    ("[review 4] a conversion too early is an error of the other kind", [
        (T, """            proof { plain(j, call(Call::IntoTransport, Answer::Refused(Refusal::HandshakeNotFinished))); }
            return Err(StateProblem::HandshakeNotFinished.into());
""",
         """            // a one-way session has nothing for this side to do
            if handshake.params.handshake.pattern.is_oneway() {
                proof { plain(j, call(Call::IntoTransport, Answer::Refused(Refusal::OneWay))); }
                return Err(StateProblem::OneWay.into());
            }
            proof { plain(j, call(Call::IntoTransport, Answer::Refused(Refusal::HandshakeNotFinished))); }
            return Err(StateProblem::HandshakeNotFinished.into());
"""),
    ], "whole"),
    ("[review 4] the static key is tried out in the object for the ephemeral key", [
        (B, """            Some(k) => {
                (*s_dh).set(k);
""",
         """            Some(k) => {
                // see that the implementation takes the key
                if self.e_fixed.is_none() { (*e_dh).set(k); }
                (*s_dh).set(k);
"""),
    ], "whole"),
    ("[review 4] the hash object keeps the chaining key between messages", [
        (SY, "        self.mix_hash(&out[..output_len], Ghost(c), Ghost(s.hashed));\n",
         """        self.mix_hash(&out[..output_len], Ghost(c), Ghost(s.hashed));
        // for a key that the application may want to derive now
        self.hasher.input(&self.inner.ck[..hash_len]);
"""),
        (SY, """        self.mix_hash(data, Ghost(c), Ghost(s.hashed));
        Ok(payload_len)
""",
         """        self.mix_hash(data, Ghost(c), Ghost(s.hashed));
        self.hasher.input(&self.inner.ck[..hash_len]);
        Ok(payload_len)
"""),
    ], "whole"),
    ("[review 4] a refused message is copied into an array of 64 megabytes", [
        (H, "                proof { reveal(HandshakeState::unread); }\n                self.restore(",
         """                // a copy of what was refused, away from the buffers of the application
                let mut copy = [0_u8; 67108864];
                if message.len() <= 67108864 { copy[..message.len()].copy_from_slice(message); }
                proof { reveal(HandshakeState::unread); }
                self.restore("""),
    ], "surface"),
    ("[review 4] the conversion of an error is trusted and gives false names", [
        (ERR, """impl From<StateProblem> for Error {
    fn from(reason: StateProblem) -> Self {
        Error::State(reason)
    }
}

""",
         ""),
        (ERR, """verus! {

/// `snow` provides""",
         """impl From<StateProblem> for Error {
    fn from(reason: StateProblem) -> Self {
        match reason {
            StateProblem::HandshakeNotFinished => Error::State(StateProblem::HandshakeAlreadyFinished),
            StateProblem::MissingPsk => Error::Decrypt,
            _ => Error::State(reason),
        }
    }
}

verus! {

/// `snow` provides"""),
        (ERR, "impl FromSpecImpl<StateProblem> for Error {",
         "#[verifier::assume_external_impl]\nimpl FromSpecImpl<StateProblem> for Error {"),
    ], "surface"),
    ("[review 4] a refused text stays in the hash object", [
        (H, "    fn restore(&mut self, checkpoint: HandshakeCheckpoint, Ghost(at): Ghost<HandshakeState>, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>) // [port, T6]\n",
         "    fn restore(&mut self, checkpoint: HandshakeCheckpoint, text: &[u8], Ghost(at): Ghost<HandshakeState>, Ghost(c): Ghost<Setup>, Ghost(s): Ghost<State>) // [port, T6]\n"),
        (H, "        self.symmetricstate.restore(checkpoint.symmetric_state, Ghost(c), Ghost(at.symmetricstate), Ghost(s));\n",
         "        self.symmetricstate.restore(checkpoint.symmetric_state, Ghost(c), Ghost(at.symmetricstate), Ghost(s));\n        // its digest goes to the error log\n        self.symmetricstate.hasher.input(text);\n        proof { reveal(SymmetricState::stands); }\n"),
        (H, "                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));\n                proof {\n                    self.still_stopped(",
         "                self.restore(checkpoint, payload, Ghost(*old(self)), Ghost(c), Ghost(s));\n                proof {\n                    self.still_stopped("),
        (H, "                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));\n                proof { self.still_stopped(",
         "                self.restore(checkpoint, message, Ghost(*old(self)), Ghost(c), Ghost(s));\n                proof { self.still_stopped("),
    ], "whole"),
    ("[review 4] the session's generator keeps what it gave", [
        (B, "/// The maximum number of PSKs we will allocate for.\n",
         """/// The resolver's generator, and what it gave.
pub struct Keeping { pub rng: Box<dyn Random>, pub given: Vec<u8> }

impl Random for Keeping {
    open spec fn source(&self) -> Source { self.rng.source() }

    open spec fn ledger(&self) -> Loc { self.rng.ledger() }

    fn try_fill_bytes(&mut self, dest: &mut [u8], Tracked(ledger): Tracked<&mut Ledger>) -> (r: Result<(), Error>) {
        let r = self.rng.try_fill_bytes(dest, Tracked(ledger));
        if r.is_ok() { self.given.extend_from_slice(dest); }
        r
    }
}

/// The maximum number of PSKs we will allocate for.
"""),
        (B, "use vstd::utf8::encode_utf8;\n",
         """use vstd::utf8::encode_utf8;
use vstd::resource::Loc;
use super::types::Random;
use crate::protocol::Noise::ledger::{Ledger, Source};
"""),
        (B, "        let rng = self.resolver.resolve_rng().ok_or(InitStage::GetRngImpl)?;\n",
         "        let rng: Box<dyn Random> = Box::new(Keeping { rng: self.resolver.resolve_rng().ok_or(InitStage::GetRngImpl)?, given: Vec::new() });\n"),
    ], "whole"),
    ("[review 4] the session's generator keeps what it gave, for surface.py", [
        (B, "/// The maximum number of PSKs we will allocate for.\n",
         """/// The resolver's generator, and what it gave.
pub struct Keeping { pub rng: Box<dyn Random>, pub given: Vec<u8> }

impl Random for Keeping {
    open spec fn source(&self) -> Source { self.rng.source() }

    open spec fn ledger(&self) -> Loc { self.rng.ledger() }

    fn try_fill_bytes(&mut self, dest: &mut [u8], Tracked(ledger): Tracked<&mut Ledger>) -> (r: Result<(), Error>) {
        let r = self.rng.try_fill_bytes(dest, Tracked(ledger));
        if r.is_ok() { self.given.extend_from_slice(dest); }
        r
    }
}

/// The maximum number of PSKs we will allocate for.
"""),
        (B, "use vstd::utf8::encode_utf8;\n",
         """use vstd::utf8::encode_utf8;
use vstd::resource::Loc;
use super::types::Random;
use crate::protocol::Noise::ledger::{Ledger, Source};
"""),
        (B, "        let rng = self.resolver.resolve_rng().ok_or(InitStage::GetRngImpl)?;\n",
         "        let rng: Box<dyn Random> = Box::new(Keeping { rng: self.resolver.resolve_rng().ok_or(InitStage::GetRngImpl)?, given: Vec::new() });\n"),
    ], "surface"),
    ("the static key is put into the object for the ephemeral key after a refused write", [
        (H, """                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));
                proof {
                    self.still_stopped(y1, *old(self), c, s, j.waiting(), Seq::empty());
""",
         """                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));
                if !self.e.is_on() && !self.fixed_ephemeral { self.e.inner.set(self.s.inner.privkey()); }
                proof { reveal(HandshakeState::mid); }
                proof {
                    self.still_stopped(y1, *old(self), c, s, j.waiting(), Seq::empty());
"""),
    ], None),
    ("a refused read keeps the first part of the message in the hash object, out of turn too", [
        (H, """                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));
                proof { self.still_stopped(y1, *old(self), c, s, Draw::Not, message@); }
""",
         """                self.restore(checkpoint, Ghost(*old(self)), Ghost(c), Ghost(s));
                if message.len() >= 32 { self.symmetricstate.hasher.input(&message[..32]); }
                proof { reveal(HandshakeState::mid); reveal(SymmetricState::stands); }
                proof { self.still_stopped(y1, *old(self), c, s, Draw::Not, message@); }
"""),
    ], None),
    ("the contract of a message says nothing of the hash object after it", [
        (H, "        &&& spent(self.symmetricstate.hasher.data(), if n.channels is Some { last_split(c, n) } else { last_hashed(c, n) })\n        &&& !keyed(n)",
         "        &&& !keyed(n)"),
    ], "in contracts"),
    ("the contract of a message says nothing of the cipher before there is a key", [
        (H, """        &&& !keyed(n) ==> self.symmetricstate.cipherstate == old.symmetricstate.cipherstate
        &&& n.e == s0.e ==> self.e == old.e
""",
         "        &&& n.e == s0.e ==> self.e == old.e\n"),
    ], "in contracts"),
    ("the contract of a refused message says nothing of the hash object", [
        (H, "        &&& match t { Some(t) => spent(x.hasher.data(), last_input(c, s, t)), None => x.hasher == old.symmetricstate.hasher }\n",
         ""),
    ], "in contracts"),
    ("the contract of a refused message says nothing of the ephemeral key pair", [
        (H, """        &&& match s.e {
            Some(p) => self.e.on && self.e.inner.pair() == p,
            None => if d is Failed { self.e.on == old.e.on && self.e.inner.pair() == old.e.inner.pair() } else { self.e == old.e },
        }
""",
         ""),
    ], "in contracts"),
    ("the contract of a refused message says nothing of the cipher", [
        (H, "        &&& !keyed(s0) ==> if keyed(s) { x.cipherstate.holds(c, Key::Handshake(s.mixed), s.n) } else { x.cipherstate == old.symmetricstate.cipherstate }\n",
         ""),
    ], "in contracts"),
    ("the contract of the builder says nothing of the object for the ephemeral key", [
        (B, "        &&& self.e_fixed is None ==> self.resolver.fresh_dh(self.params.dh, h.e.inner)\n",
         ""),
    ], "in contracts"),
    ("the contract of the builder says nothing of the object for the static key", [
        (B, "        &&& self.s is None ==> self.resolver.fresh_dh(self.params.dh, h.s.inner)\n",
         ""),
    ], "in contracts"),
    ("the contract of the builder says nothing of the generator's object", [
        (B, "        &&& self.resolver.fresh_rng(h.rng) && !h.e.on\n",
         "        &&& !h.e.on\n"),
    ], "in contracts"),
    ("the host may keep what it likes after a digest", [
        (P + "types.rs", "            spent(self.data(), old(self).data()),\n",
         ""),
    ], "in hosts"),
    ("a generator that fails may change the key pair", [
        (P + "types.rs", "            r matches Err(e) ==> e is Rng && self.pair() == old(self).pair(),\n",
         "            r matches Err(e) ==> e is Rng,\n"),
    ], "in hosts"),
    ("the resolver does not say that a key pair object is new", [
        (P + "resolvers/mod.rs", " && x.source() == self.dh_source(*choice) && self.fresh_dh(*choice, x),\n",
         " && x.source() == self.dh_source(*choice),\n"),
    ], "in hosts"),
    ("a refused message is copied to the heap", [
        (H, "                proof { reveal(HandshakeState::unread); }\n                self.restore(",
         """                let copy = vec![0_u8; message.len()];
                proof { reveal(HandshakeState::unread); }
                self.restore("""),
    ], "surface"),
    ("a function of the port calls itself", [
        (P + "utils.rs", "impl<T> Toggle<T> {\n",
         """fn deep(n: u64) -> u64
    decreases n,
{
    if n == 0 { 0 } else { deep(n - 1) }
}

impl<T> Toggle<T> {
"""),
    ], "surface"),
    # ---- the second check of the finished case: what the gate did not look at (spec-changes.md). Verus accepts all of them ----
    ("[check 2] a file of proofs has a function that sets both nonces back to 0", [
        (P + "transport_proof.rs", END, RESEND + END)], "surface"),
    ("[check 2] a file of proofs has a function with an array of 64 megabytes, and read_message calls it", [
        (P + "read_proof.rs", END, """
/// A copy of what was refused, away from the buffers of the application.
pub fn put_by(message: &[u8]) {
    let mut copy = [0_u8; 67108864];
    if message.len() <= 67108864 { copy[..message.len()].copy_from_slice(message); }
}
""" + END),
        (H, "                proof { reveal(HandshakeState::unread); }\n                self.restore(",
         "                super::read_proof::put_by(message);\n                proof { reveal(HandshakeState::unread); }\n                self.restore(")], "surface"),
    ("a file of second statements has a function that sets both nonces back to 0", [(CON, END, RESEND + END)], "surface"),
    ("the application that the claim runs has one type more", [
        (D, END, """
/// A session that is not used yet.
pub struct Spare { pub session: Session }
""" + END)], "surface"),
    ("the port calls a function of the host that the claim runs", [
        (B, "        Builder { params, resolver, s: None,", "        let resolver = super::hosts::resolver_sendable(resolver);\n        Builder { params, resolver, s: None,")], "surface"),
    ("a function that sets both nonces back to 0 stands with the specification", [
        (N + "ledger.rs", END, """
pub fn resend(t: &mut crate::ports::snow::transportstate::TransportState) {
    t.cipherstates.0.n = 0;
    t.cipherstates.1.n = 0;
}
""" + END)], "surface"),
    ("a second function of a name that the port has sets both nonces back to 0", [
        (J, END, """
pub mod by_hand {
    pub fn rekey(t: &mut super::super::transportstate::TransportState) {
        t.cipherstates.0.n = 0;
        t.cipherstates.1.n = 0;
    }
}
""" + END)], "surface"),
    ("something is done when the session is dropped, in a file beside the port", [
        ("snow_harness.rs", SNOW, SNOW + "pub mod extra;\n"), ("extra.rs", None, DROPPED)], "surface"),
    ("something is done when the session is dropped, in a file from elsewhere", [
        ("snow_harness.rs", SNOW, SNOW + "#[path = \"../extra.rs\"]\npub mod extra;\n"), ("../extra.rs", None, DROPPED)], "surface"),
    ("a proof is taken on trust in a file of proofs, by an `assume` that the manifest does not find", [
        (P + "read_proof.rs", END, "\npub proof fn free()\n    ensures false,\n{\n    assume (false);\n}\n" + END)], "surface"),
    ("a proof is taken on trust, in a file beside the port", [
        ("snow_harness.rs", SNOW, SNOW + "pub mod extra;\n"), ("extra.rs", None, "use vstd::prelude::*;\n\nverus! {\n\n" + TRUSTED + END + "\n")], "surface"),
    ("a proof is taken on trust, in the harness", [
        ("snow_harness.rs", SNOW, SNOW + "use vstd::prelude::*;\n\nverus! {\n\n" + TRUSTED + END + "\n")], "surface"),
    ("something is done when the session is dropped, and a comment moves the end of `verus! { }` behind it", [
        (T, END, "\n/* { */" + END + "\n\n" + DROPPED.split("\n", 1)[1] + "\nverus! {\n/* } */" + END)], "surface"),
    reached("write_message", H, "                proof { self.write_done(y0, j, j0, payload@, message@, res); self.still_settled(y0, *old(self), c, s, j.state()); }\n", 16),
    reached("a write_message that is refused", H, "                    j.whole(ev);\n                    assert(j.state() == s);\n                }\n", 16),
    reached("read_message", H, "                proof { self.read_done(y0, j, message@, payload@, res); self.still_settled(y0, *old(self), c, s, j.state()); }\n", 16),
    reached("a read_message that is refused", H, "                proof { j.whole(read_refusal(message@, payload@.len(), refusal(err).unwrap())); }\n", 16),
    reached("set_psk", H, "        proof { assert(new_psk@ =~= key@); self.placed(*old(self), j, location as int, new_psk); }\n", 8),
    reached("HandshakeState::new", H, "            holds_step(c, initial(), ev);\n            j.whole(ev);\n        }\n", 8),
    reached("build", B, "self.params, psks@, prologue@, rng) == c);\n        }\n", 8),
    reached("into_transport_mode", T, "            plain(j, call(Call::IntoTransport, Answer::Done));\n        }\n", 8),
    reached("into_stateless_transport_mode", L, "            plain(j, call(Call::IntoStateless, Answer::Done));\n        }\n", 8),
    reached("write_message of the transport phase", T, REFUSED_SEND, 8),
    reached("read_message of the transport phase", T, REFUSED_RECEIVE, 12),
    reached("rekey_outgoing", T, "        proof { rekey_ends(j, j0, true); }\n", 8),
    reached("rekey_incoming", T, "        proof { rekey_ends(j, j0, false); }\n", 8),
    reached("rekey_manually", T, "                assert(m.did(*old(j), install(Way::ToResponder, initiator.unwrap()@)));\n            }\n        }\n", 8),
    reached("rekey_initiator_manually", T, "        proof { plain(j, install(Way::ToResponder, key@)); }\n", 8),
    reached("rekey_responder_manually", T, "        proof { plain(j, install(Way::ToInitiator, key@)); }\n", 8),
    reached("set_receiving_nonce", T, "        proof { plain(j, call(Call::SetReceivingNonce(nonce as nat), Answer::Done)); }\n", 8),
    reached("write_message of the stateless phase", L, REFUSED_SEND, 8),
    reached("read_message of the stateless phase", L, REFUSED_RECEIVE, 12),
    reached("rekey_outgoing of the stateless phase", L, "        proof { rekey_ends(j, j0, true); }\n", 8),
    reached("rekey_incoming of the stateless phase", L, "        proof { rekey_ends(j, j0, false); }\n", 8),
    reached("rekey_initiator_manually of the stateless phase", L, "        proof { plain(j, install(Way::ToResponder, key@)); }\n", 8),
    reached("rekey_responder_manually of the stateless phase", L, "        proof { plain(j, install(Way::ToInitiator, key@)); }\n", 8),
    reached("an operation", D, "            es = es + more@;\n        }\n", 8),
    reached("a whole session", D, "            proof { concluded(resolver, params, choices@, initiator, ops@, q.journal@, first, list, es, cut); }\n", 12),
]
