//! Proof only: a message that is being read, token by token. Nothing is encrypted for it, so it is recorded at its end.
use vstd::prelude::*;
use super::handshakestate::setup_ok;
use super::journal::Journal;
use super::types::{cipher_ok, dh_ok, suite_ok};
use crate::protocol::Noise::crypto::{maxmsglen, taglen, Bytes};
use crate::protocol::Noise::pattern::Token;
use crate::protocol::Noise::safety::*;
use crate::protocol::Noise::session::{self, *};
use crate::protocol::Noise::walks::*;

verus! {

pub open spec fn read_refusal(message: Bytes, room: nat, x: Refusal) -> Event {
    Event { call: Call::Read { message, room }, draw: Draw::Not, answer: Answer::Refused(x) }
}

/// The call: what it was given, and the journal when it began.
pub ghost struct Reading {
    pub j0: Journal,
    pub message: Bytes,
    pub room: nat,
}

impl Reading {
    pub open spec fn c(self) -> Setup { self.j0.setup() }
    pub open spec fn s(self) -> State { self.j0.state() }

    /// The tokens of the message.
    pub open spec fn ts(self) -> Seq<Token> { present(self.c(), self.s()) }

    /// The state after the first `k` tokens, and what is left of the message.
    #[verifier::opaque]
    pub open spec fn at(self, k: int) -> Walk { read_tokens(self.c(), Walk { s: self.s(), text: self.message }, self.ts().take(k)) }

    /// It is the other party's turn to write.
    #[verifier::opaque]
    pub open spec fn turn(self) -> bool {
        let c = self.c();
        let s = self.s();
        holds(c, s) && shaped(c.pattern) && setup_ok(c) && s.phase is Handshake && !my_turn(c, s) && !finished(c, s) && message_shaped(self.ts())
            && self.message.len() <= maxmsglen()
    }

    /// The first `k` tokens are read.
    #[verifier::opaque]
    pub open spec fn stage(self, k: int) -> bool {
        self.turn() && 0 <= k <= self.ts().len() && read_fault(self.c(), Walk { s: self.s(), text: self.message }, self.ts().take(k)) is None
    }

    /// The model refuses the call for this reason.
    #[verifier::opaque]
    pub open spec fn refused(self, x: Refusal) -> bool { can(self.c(), self.s(), read_refusal(self.message, self.room, x)) }

    pub proof fn opened(self)
        requires
            holds(self.c(), self.s()), setup_ok(self.c()), self.s().phase is Handshake, !my_turn(self.c(), self.s()), !finished(self.c(), self.s()),
            self.message.len() <= maxmsglen(),
        ensures self.turn(), self.stage(0), self.at(0) == (Walk { s: self.s(), text: self.message }),
    {
        reveal(Reading::turn); reveal(Reading::stage); reveal(Reading::at);
        standard_shaped(self.c());
        assert(self.ts().take(0) =~= Seq::empty());
    }

    /// Nothing spoke against these tokens.
    pub proof fn comes_to(self, k: int)
        requires self.stage(k),
        ensures
            0 <= k <= self.ts().len(), !my_turn(self.c(), self.s()), !finished(self.c(), self.s()), self.message.len() <= maxmsglen(),
            read_tokens(self.c(), Walk { s: self.s(), text: self.message }, self.ts().take(k)) == self.at(k),
            read_fault(self.c(), Walk { s: self.s(), text: self.message }, self.ts().take(k)) is None,
    {
        reveal(Reading::turn); reveal(Reading::stage); reveal(Reading::at);
    }

    /// The message is too long, it is not the other party's turn to write, or there is nothing more to read.
    pub proof fn not_now(self, x: Refusal)
        requires self.s().phase is Handshake, x is Input && self.message.len() > maxmsglen() || x is NotTurnToRead && my_turn(self.c(), self.s()) || x is HandshakeAlreadyFinished && finished(self.c(), self.s()),
        ensures self.refused(x),
    {
        reveal(Reading::refused);
    }

    /// What the first `k` tokens leave for the one at `k`: the message is refused there for a true reason, or it is read.
    #[verifier::spinoff_prover]
    pub proof fn token(self, k: int)
        requires self.stage(k), k < self.ts().len(),
        ensures ({
            let c = self.c();
            let t = self.ts()[k];
            let w = self.at(k);
            &&& w.s.n < 1000 && w.s.pos == self.s().pos && w.s.psks == self.s().psks && w.s.e == self.s().e && w.s.phase is Handshake && w.text.len() <= maxmsglen()
            &&& needs_e(c, t) ==> w.s.e is Some
            &&& t matches Token::Psk(n) ==> n < 10
            &&& unreadable(c, w, t) matches Some(x) ==> self.refused(x)
            &&& unreadable(c, w, t) is None ==> self.at(k + 1) == read_token(c, w, t) && self.stage(k + 1)
        }),
    {
        reveal(Reading::turn); reveal(Reading::stage); reveal(Reading::at); reveal(Reading::refused);
        let c = self.c();
        let s = self.s();
        let ts = self.ts();
        let w0 = Walk { s, text: self.message };
        read_next(c, w0, ts, k);
        read_walking(c, s, self.message, ts, k);
        read_e(c, w0, ts.take(k));
        read_shorter(c, w0, ts.take(k));
        if needs_e(c, ts[k]) { own_e_read(c, s, ts, k); }
        if unreadable(c, self.at(k), ts[k]) is Some { read_fault_stays(c, w0, ts, k + 1); read_kinds(c, w0, ts); }
    }

    /// All tokens are read. What is left is the payload.
    #[verifier::spinoff_prover]
    pub proof fn at_end(self)
        requires self.stage(self.ts().len() as int),
        ensures ({
            let c = self.c();
            let s = self.s();
            let w = self.at(self.ts().len() as int);
            let p = opened_text(c, w.s, w.text);
            let x = decrypt_and_hash(w.s, w.text);
            let n = after_read(c, s, self.message);
            &&& w == read_tokens(c, Walk { s, text: self.message }, present(c, s)) && read_fault(c, Walk { s, text: self.message }, present(c, s)) is None
            &&& !my_turn(c, s) && !finished(c, s) && self.message.len() <= maxmsglen()
            &&& w.s.n < 1000 && w.s.pos == s.pos && w.s.channels == s.channels && w.s.phase == s.phase && w.s.sealed == s.sealed && n.sealed == s.sealed
            &&& p is None || p.unwrap().len() > self.room ==> self.refused(Refusal::Decrypt)
            &&& p is Some && p.unwrap().len() <= self.room ==> can(c, s, read_event(c, s, self.message, self.room))
            &&& read_event(c, s, self.message, self.room).answer == Answer::Octets(p.unwrap())
            &&& State { pos: s.pos, channels: s.channels, ..n } == x && n.phase == s.phase && n.pos == s.pos + 1
            &&& n.channels == if s.pos + 1 == c.pattern.messages.len() { Some(session::split(x)) } else { None }
            &&& x.rs == w.s.rs && x.re == w.s.re && x.psks == w.s.psks && x.pos == w.s.pos && x.e == w.s.e
        }),
    {
        reveal(Reading::turn); reveal(Reading::stage); reveal(Reading::at); reveal(Reading::refused);
        let ts = self.ts();
        let w0 = Walk { s: self.s(), text: self.message };
        assert(ts.take(ts.len() as int) =~= ts);
        read_walking(self.c(), self.s(), self.message, ts, ts.len() as int);
        read_shorter(self.c(), w0, ts);
        assert(!ts.contains(Token::E) || !my_turn(self.c(), self.s()));
    }
}

/// Reading takes from the message, and encrypts nothing.
pub proof fn read_shorter(c: Setup, w: Walk, ts: Seq<Token>)
    requires read_fault(c, w, ts) is None,
    ensures read_tokens(c, w, ts).text.len() <= w.text.len(), read_tokens(c, w, ts).s.sealed == w.s.sealed,
    decreases ts.len(),
{
    if ts.len() > 0 { read_shorter(c, w, ts.drop_last()); }
}

/// The reasons that come from the tokens are not the ones that have a meaning of their own.
pub proof fn read_kinds(c: Setup, w: Walk, ts: Seq<Token>)
    ensures read_fault(c, w, ts) matches Some(x) ==> x is MissingKeyMaterial || x is MissingPsk || x is Dh || x is Input || x is Decrypt,
    decreases ts.len(),
{
    if ts.len() > 0 { read_kinds(c, w, ts.drop_last()); }
}

/// A static key that authenticates has the size of a public key.
pub proof fn static_read(c: Setup, w: Walk)
    requires setup_ok(c), w.text.len() >= static_size(c, w.s),
    ensures opened_text(c, w.s, w.text.take(static_size(c, w.s) as int)) matches Some(p) ==> p.len() == c.suite.dh.publen,
{
    reveal(suite_ok);
}

} // verus!
