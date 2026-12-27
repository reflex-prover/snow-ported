//! Proof only: a message that is being written, token by token, and where the journal stands meanwhile.
use vstd::prelude::*;
use super::constants::{MAXDHLEN, TAGLEN};
use super::handshakestate::setup_ok;
use super::journal::{seals_of, At, Journal};
use super::types::{dh_ok, suite_ok};
use super::utils::rest_kept;
use crate::protocol::Noise::crypto::{maxmsglen, taglen, Bytes, Pair};
use crate::protocol::Noise::pattern::Token;
use crate::protocol::Noise::safety::*;
use crate::protocol::Noise::schedule::*;
use crate::protocol::Noise::session::{self, *};
use crate::protocol::Noise::walks::*;

verus! {

/// The call: what it was given, and the journal when it began.
pub ghost struct Writing {
    pub j0: Journal,
    pub payload: Bytes,
    pub room: nat,
    /// What was in the buffer.
    pub before: Bytes,
}

/// The first `k` tokens are written, to `text`, and `d` was drawn for them.
#[verifier::opaque]
pub open spec fn so_far(c: Setup, s: State, ts: Seq<Token>, k: int, d: Draw, text: Bytes) -> bool {
    let w = Walk { s, text: Seq::empty() };
    let e = ephemeral(c, d);
    &&& write_fault(c, w, ts.take(k), e) is None
    &&& text == write_tokens(c, w, ts.take(k), e).text
    &&& text.len() == tokens_size(c, keyed(s), ts.take(k))
    &&& text.len() <= (if includes(ts.take(k), Token::E) { MAXDHLEN as int } else { 0 }) + (if includes(ts.take(k), Token::S) { MAXDHLEN + TAGLEN } else { 0 })
    &&& if includes(ts.take(k), Token::E) && c.fixed_e is None { d is Pair } else { d is Not }
    &&& d matches Draw::Pair(p) ==> p.public == (c.suite.dh.public)(p.private)
}

/// What `check_rest` found out about the tokens from `from` on, and about a message of `size` octets.
#[verifier::opaque]
pub open spec fn rest_checked(c: Setup, s: State, ts: Seq<Token>, from: int, size: int, room: int, x: Option<Refusal>) -> bool {
    let fine = forall|k: int| from <= k < ts.len() ==> lacking(c, s, #[trigger] ts[k]) is None;
    let fits = size <= room && size <= maxmsglen();
    match x {
        None => fine && fits,
        Some(y) => y is Input && !fits || exists|m: int| #![trigger ts[m]] from <= m < ts.len() && lacking(c, s, ts[m]) == x
            && forall|k: int| from <= k < m ==> lacking(c, s, #[trigger] ts[k]) is None,
    }
}

impl Writing {
    pub open spec fn c(self) -> Setup { self.j0.setup() }
    pub open spec fn s(self) -> State { self.j0.state() }

    /// The tokens of the message.
    pub open spec fn ts(self) -> Seq<Token> { present(self.c(), self.s()) }

    /// The call as it is recorded when it succeeds.
    #[verifier::opaque]
    pub open spec fn event(self, d: Draw) -> Event { write_event(self.c(), self.s(), self.payload, self.room, d) }

    /// The state and the message after the first `k` tokens.
    #[verifier::opaque]
    pub open spec fn at(self, k: int, d: Draw) -> Walk {
        write_tokens(self.c(), Walk { s: self.s(), text: Seq::empty() }, self.ts().take(k), ephemeral(self.c(), d))
    }

    /// It is this party's turn to write.
    #[verifier::opaque]
    pub open spec fn turn(self) -> bool {
        let c = self.c();
        let s = self.s();
        holds(c, s) && shaped(c.pattern) && setup_ok(c) && s.phase is Handshake && my_turn(c, s) && !finished(c, s) && message_shaped(self.ts())
    }

    /// The first `k` tokens are written, to `text`. Either nothing is recorded yet, or the call is, as it will end, with the
    /// encryptions made so far.
    #[verifier::opaque]
    pub open spec fn stage(self, j: Journal, k: int, d: Draw, text: Bytes, begun: bool) -> bool {
        let c = self.c();
        let s = self.s();
        &&& self.turn() && 0 <= k <= self.ts().len() && j.setup() == c
        &&& so_far(c, s, self.ts(), k, d, text)
        &&& if begun {
            &&& can(c, s, self.event(d))
            &&& j.within(self.j0, self.event(d), self.at(k, d).s.sealed.skip(s.sealed.len() as int))
            &&& includes(self.ts().take(k), Token::S)
        } else { j.ready(d) && j.as_before(self.j0) && self.at(k, d).s.sealed == s.sealed }
    }

    /// The model refuses the call for this reason.
    #[verifier::opaque]
    pub open spec fn refused(self, d: Draw, x: Refusal) -> bool { can(self.c(), self.s(), write_refusal(self.payload, self.room, d, x)) }

    /// Nothing speaks against the first `k` tokens. Out of turn there are none that this party could write.
    #[verifier::opaque]
    pub open spec fn writable(self, k: int, d: Draw) -> bool {
        k == 0 || my_turn(self.c(), self.s()) && !finished(self.c(), self.s())
            && write_fault(self.c(), Walk { s: self.s(), text: Seq::empty() }, self.ts().take(k), ephemeral(self.c(), d)) is None
    }

    /// What a message that is refused leaves in the buffer: its first tokens, as they would have been sent, and behind them what was
    /// there.
    pub open spec fn partly(self, d: Draw, buffer: Bytes) -> bool {
        exists|k: int| 0 <= k <= self.ts().len() && self.writable(k, d) && buffer == #[trigger] self.at(k, d).text + self.before.skip(self.at(k, d).text.len() as int)
    }

    /// Nothing was written yet.
    pub proof fn untouched(self, d: Draw)
        ensures self.partly(d, self.before),
    {
        reveal(Writing::at); reveal(Writing::writable);
        assert(self.ts().take(0) =~= Seq::empty());
        assert(self.at(0, d).text =~= Seq::empty());
        assert(self.before =~= self.at(0, d).text + self.before.skip(0));
    }

    /// The first `k` tokens were.
    pub proof fn left_there(self, j: Journal, k: int, d: Draw, text: Bytes, begun: bool, buffer: Bytes)
        requires self.stage(j, k, d, text, begun), text.len() <= buffer.len(), text == buffer.take(text.len() as int), rest_kept(buffer, self.before, text.len() as int),
        ensures self.partly(d, buffer), self.ts()[k] is E && k < self.ts().len() ==> self.partly(Draw::Failed, buffer),
    {
        reveal(Writing::turn); reveal(Writing::stage); reveal(Writing::at); reveal(Writing::writable); reveal(so_far);
        assert(self.at(k, d).text == text && self.writable(k, d));
        assert(buffer =~= text + self.before.skip(text.len() as int));
        if k < self.ts().len() && self.ts()[k] is E {
            before_e(self.c(), Walk { s: self.s(), text: Seq::empty() }, self.ts(), ephemeral(self.c(), d), ephemeral(self.c(), Draw::Failed), k);
            assert(self.at(k, Draw::Failed).text == text && self.writable(k, Draw::Failed));
        }
    }

    /// Nothing spoke against these tokens; and what is drawn for the next one, if that is an "e", makes no difference to them.
    pub proof fn comes_to(self, j: Journal, k: int, d: Draw, text: Bytes, begun: bool)
        requires self.stage(j, k, d, text, begun),
        ensures ({
            let w = Walk { s: self.s(), text: Seq::empty() };
            &&& 0 <= k <= self.ts().len() && my_turn(self.c(), self.s()) && !finished(self.c(), self.s())
            &&& write_tokens(self.c(), w, self.ts().take(k), ephemeral(self.c(), d)) == self.at(k, d) && write_fault(self.c(), w, self.ts().take(k), ephemeral(self.c(), d)) is None
            &&& k < self.ts().len() && self.ts()[k] is E ==> {
                &&& self.at(k, d).s.e == self.s().e
                &&& write_tokens(self.c(), w, self.ts().take(k), ephemeral(self.c(), Draw::Failed)) == self.at(k, d)
                &&& write_fault(self.c(), w, self.ts().take(k), ephemeral(self.c(), Draw::Failed)) is None
            }
        }),
    {
        reveal(Writing::turn); reveal(Writing::stage); reveal(Writing::at); reveal(so_far);
        let w = Walk { s: self.s(), text: Seq::empty() };
        if k < self.ts().len() && self.ts()[k] is E {
            no_e_before(self.c(), self.s(), self.ts(), k);
            write_e(self.c(), w, self.ts(), ephemeral(self.c(), d), k);
            before_e(self.c(), w, self.ts(), ephemeral(self.c(), d), ephemeral(self.c(), Draw::Failed), k);
        }
    }

    /// The next encryption is `x`, after `made`.
    pub open spec fn place(self, d: Draw, made: Seq<Seal>) -> At { At { old: self.j0, e: self.event(d), made } }

    /// The encryptions of the tokens.
    #[verifier::opaque]
    pub open spec fn made(self, d: Draw) -> Seq<Seal> { self.at(self.ts().len() as int, d).s.sealed.skip(self.s().sealed.len() as int) }

    /// Before the first token.
    pub proof fn opened(self)
        requires
            self.j0.inv(), holds(self.c(), self.s()), setup_ok(self.c()), self.s().phase is Handshake, my_turn(self.c(), self.s()), !finished(self.c(), self.s()),
        ensures self.turn(), self.stage(self.j0, 0, Draw::Not, Seq::empty(), false), self.at(0, Draw::Not) == (Walk { s: self.s(), text: Seq::empty() }),
    {
        reveal(Writing::turn); reveal(Writing::stage); reveal(Writing::at); reveal(so_far);
        standard_shaped(self.c());
        write_begins(self.c(), self.s(), self.ts(), ephemeral(self.c(), Draw::Not));
    }

    /// It is not this party's turn to write, or there is nothing more to write.
    pub proof fn not_now(self, x: Refusal)
        requires
            self.s().phase is Handshake,
            x is NotTurnToWrite && !my_turn(self.c(), self.s()) || x is HandshakeAlreadyFinished && my_turn(self.c(), self.s()) && finished(self.c(), self.s()),
        ensures self.refused(Draw::Not, x),
    {
        reveal(Writing::refused);
        write_cannot(self.c(), self.s(), self.payload, self.room, Draw::Not, x);
    }

    /// What the first `k` tokens leave for the one at `k`: it is refused for a true reason, or it is written.
    #[verifier::spinoff_prover]
    pub proof fn token(self, j: Journal, k: int, d: Draw, text: Bytes, begun: bool)
        requires self.stage(j, k, d, text, begun), k < self.ts().len(),
        ensures ({
            let c = self.c();
            let t = self.ts()[k];
            let w = self.at(k, d);
            let lack = if t is S && c.s is None { Some(Refusal::MissingKeyMaterial) } else { lacking(c, w.s, t) };
            let more = match t { Token::E => c.suite.dh.publen, Token::S => static_size(c, w.s), _ => 0 };
            &&& w.text == text && text.len() <= 200 && w.s.n < 1000 && w.s.pos == self.s().pos && w.s.psks == self.s().psks && w.s.phase is Handshake
            &&& needs_e(c, t) ==> w.s.e is Some
            &&& t matches Token::Psk(n) ==> n < 10
            &&& !begun ==> j.ready(d) && j.as_before(self.j0)
            &&& lack matches Some(x) ==> !begun && self.refused(d, x)
            &&& text.len() + more > self.room ==> !begun && self.refused(d, Refusal::Input)
            &&& t is E ==> !begun && d is Not && self.s().e is None && (c.fixed_e is None ==> self.refused(Draw::Failed, Refusal::Rng))
            &&& t is S ==> !begun
            &&& !(t is E) && !(t is S) && lack is None ==> self.at(k + 1, d) == write_token(c, w, t, ephemeral(c, d)) && self.stage(j, k + 1, d, text, begun)
        }),
    {
        reveal(Writing::turn); reveal(Writing::stage); reveal(Writing::at); reveal(Writing::refused); reveal(Writing::event); reveal(so_far);
        let c = self.c();
        let s = self.s();
        let ts = self.ts();
        let e = ephemeral(c, d);
        let w0 = Walk { s, text: Seq::empty() };
        assert(dh_ok(c.suite.dh)) by { reveal(suite_ok); }
        write_next(c, w0, ts, e, k);
        size_next(c, keyed(s), ts, k);
        size_grows(c, keyed(s), ts, k + 1);
        write_keyed(c, w0, ts, e, k);
        write_walking(c, s, ts, e, k);
        passed_e(ts, k, c, d);
        if ts[k] is S { no_second_s(ts, k); }
        if ts[k] is E {
            no_e_before(c, s, ts, k);
            write_e(c, w0, ts, e, k);
            if c.fixed_e is None { write_cannot(c, s, self.payload, self.room, Draw::Failed, Refusal::Rng); }
        }
        if begun { write_could(c, s, self.payload, self.room, d); }
        if write_fault(c, w0, ts.take(k + 1), e) is Some {
            let x = write_fault(c, w0, ts.take(k + 1), e).unwrap();
            write_lacks(c, s, self.payload, self.room, d, k + 1);
            if begun { write_fault_stays(c, w0, ts, e, k + 1); }
            write_cannot(c, s, self.payload, self.room, d, x);
        }
        if tokens_size(c, keyed(s), ts.take(k + 1)) > self.room { write_cannot(c, s, self.payload, self.room, d, Refusal::Input); }
        if needs_e(c, ts[k]) { own_e_written(c, s, ts, e, k); }
    }

    /// With the ephemeral key `p`, drawn or fixed, the "e" is written.
    pub proof fn e_written(self, from: Journal, j: Journal, k: int, p: Pair, text: Bytes)
        requires
            self.stage(from, k, Draw::Not, text, false), k < self.ts().len(), self.ts()[k] is E,
            p.public == (self.c().suite.dh.public)(p.private), self.c().fixed_e is Some ==> p == self.c().fixed_e.unwrap(),
            j.ready(if self.c().fixed_e is None { Draw::Pair(p) } else { Draw::Not }), j.as_before(self.j0),
        ensures ({
            let d = if self.c().fixed_e is None { Draw::Pair(p) } else { Draw::Not };
            &&& self.at(k + 1, d) == write_token(self.c(), self.at(k, Draw::Not), Token::E, p)
            &&& self.stage(j, k + 1, d, text + p.public, false) && j.setup() == self.c()
        }),
    {
        reveal(Writing::turn); reveal(Writing::stage); reveal(Writing::at); reveal(so_far);
        let c = self.c();
        let s = self.s();
        let ts = self.ts();
        let e = ephemeral(c, Draw::Not);
        let w0 = Walk { s, text: Seq::empty() };
        assert(dh_ok(c.suite.dh)) by { reveal(suite_ok); }
        no_e_before(c, s, ts, k);
        before_e(c, w0, ts, e, p, k);
        write_next(c, w0, ts, p, k);
        size_next(c, keyed(s), ts, k);
    }

    /// At the "s": no later token adds to the message.
    pub proof fn at_s(self, j: Journal, k: int, d: Draw, text: Bytes)
        requires self.stage(j, k, d, text, false), k < self.ts().len(), self.ts()[k] is S,
        ensures
            self.at(k, d).s.sealed == self.s().sealed, message_shaped(self.ts()), present(self.c(), self.at(k, d).s) == self.ts(), !finished(self.c(), self.at(k, d).s),
            forall|i: int| k < i < self.ts().len() ==>
                (needs_e(self.c(), #[trigger] self.ts()[i]) ==> self.at(k, d).s.e is Some) && !(self.ts()[i] is E) && !(self.ts()[i] is S),
    {
        reveal(Writing::turn); reveal(Writing::stage); reveal(Writing::at); reveal(so_far);
        let ts = self.ts();
        no_second_s(ts, k);
        own_e_written(self.c(), self.s(), ts, ephemeral(self.c(), d), k);
        write_walking(self.c(), self.s(), ts, ephemeral(self.c(), d), k);
        assert forall|i: int| k < i < ts.len() implies !(#[trigger] ts[i] is E) && !(ts[i] is S) by { assert(ts[k] is S); }
    }

    /// The message cannot be finished, and is refused at its "s".
    #[verifier::spinoff_prover]
    pub proof fn rest_refused(self, j: Journal, k: int, d: Draw, text: Bytes, x: Refusal)
        requires
            self.stage(j, k, d, text, false), k < self.ts().len(), self.ts()[k] is S, self.c().s is Some, keyed(self.at(k, d).s),
            rest_checked(self.c(), self.at(k, d).s, self.ts(), k + 1, text.len() + self.c().suite.dh.publen + TAGLEN + self.payload.len() + TAGLEN, self.room as int, Some(x)),
        ensures self.refused(d, x),
    {
        reveal(Writing::turn); reveal(Writing::stage); reveal(Writing::at); reveal(Writing::refused); reveal(so_far); reveal(rest_checked);
        let c = self.c();
        let s = self.s();
        let ts = self.ts();
        let e = ephemeral(c, d);
        let w0 = Walk { s, text: Seq::empty() };
        let at = self.at(k, d).s;
        assert(dh_ok(c.suite.dh)) by { reveal(suite_ok); }
        write_keyed(c, w0, ts, e, k);
        passed_e(ts, k, c, d);
        if exists|m: int| #![trigger ts[m]] k + 1 <= m < ts.len() && lacking(c, at, ts[m]) == Some(x) && forall|i: int| k + 1 <= i < m ==> lacking(c, at, #[trigger] ts[i]) is None {
            let m = choose|m: int| #![trigger ts[m]] k + 1 <= m < ts.len() && lacking(c, at, ts[m]) == Some(x) && forall|i: int| k + 1 <= i < m ==> lacking(c, at, #[trigger] ts[i]) is None;
            rest_faulty(c, w0, ts, e, k, m);
            assert(ts.take(ts.len() as int) =~= ts);
            write_lacks(c, s, self.payload, self.room, d, ts.len() as int);
        } else {
            rest_size(c, s, ts, e, k, self.payload);
        }
        write_cannot(c, s, self.payload, self.room, d, x);
    }

    /// The "s" is about to be encrypted. The message can be finished, so the call is recorded, and this is its first encryption.
    #[verifier::spinoff_prover]
    pub proof fn s_begins(self, tracked j: &mut Journal, k: int, d: Draw, text: Bytes)
        requires
            self.stage(*old(j), k, d, text, false), k < self.ts().len(), self.ts()[k] is S, self.c().s is Some, keyed(self.at(k, d).s),
            rest_checked(self.c(), self.at(k, d).s, self.ts(), k + 1, text.len() + self.c().suite.dh.publen + TAGLEN + self.payload.len() + TAGLEN, self.room as int, None),
        ensures
            j.setup() == self.c(), can(self.c(), self.s(), self.event(d)),
            self.place(d, seq![]).next(*j, next_seal(self.c(), passed(self.at(k, d).s, Token::S), self.c().s.unwrap().public)),
    {
        reveal(Writing::turn); reveal(Writing::stage); reveal(Writing::at); reveal(Writing::event); reveal(so_far); reveal(rest_checked);
        let c = self.c();
        let s = self.s();
        let ts = self.ts();
        let e = ephemeral(c, d);
        let w0 = Walk { s, text: Seq::empty() };
        let n = ts.len() as int;
        let public = c.s.unwrap().public;
        assert(dh_ok(c.suite.dh)) by { reveal(suite_ok); }
        assert(ts.take(n) =~= ts);
        write_keyed(c, w0, ts, e, k);
        rest_fine(c, w0, ts, e, k, n);
        rest_size(c, s, ts, e, k, self.payload);
        assert(includes(ts, Token::E) == includes(ts.take(k), Token::E)) by {
            if includes(ts, Token::E) {
                let i = choose|i: int| 0 <= i < n && #[trigger] ts[i] == Token::E;
                assert(i < k) by { if i > k { assert(ts[k] is S); } }
                assert(ts.take(k)[i] == Token::E);
            }
            if includes(ts.take(k), Token::E) { let i = choose|i: int| 0 <= i < k && #[trigger] ts.take(k)[i] == Token::E; assert(ts[i] == Token::E); }
        }
        write_can(c, s, self.payload, self.room, d);
        made_next(c, s, ts, e, k, self.payload, d);
        let x = next_seal(c, self.at(k, d).s, public);
        assert(next_seal(c, passed(self.at(k, d).s, Token::S), public) == x);
        assert(Seq::<Seal>::empty().push(x) =~= seq![x]);
        reveal(seals_of);
        let from = *j;
        j.begin(self.event(d));
        j.begun_from(from, self.j0, self.event(d), seq![]);
        j.begun(self.j0, self.event(d), seq![]);
    }

    /// The "s" is written, and the call recorded if that was an encryption.
    pub proof fn s_written(self, from: Journal, j: Journal, k: int, d: Draw, text: Bytes)
        requires
            self.stage(from, k, d, text, false), k < self.ts().len(), self.ts()[k] is S, self.c().s is Some,
            if keyed(self.at(k, d).s) {
                &&& can(self.c(), self.s(), self.event(d))
                &&& self.place(d, seq![]).then(j, next_seal(self.c(), passed(self.at(k, d).s, Token::S), self.c().s.unwrap().public))
            } else { j == from },
        ensures
            self.at(k + 1, d) == write_token(self.c(), self.at(k, d), Token::S, ephemeral(self.c(), d)),
            text.len() + static_size(self.c(), self.at(k, d).s) <= 200, j.setup() == self.c(),
            self.stage(j, k + 1, d, text + sealed_text(self.c(), passed(self.at(k, d).s, Token::S), self.c().s.unwrap().public), keyed(self.at(k, d).s)),
    {
        reveal(Writing::turn); reveal(Writing::stage); reveal(Writing::at); reveal(so_far);
        let c = self.c();
        let s = self.s();
        let ts = self.ts();
        let e = ephemeral(c, d);
        let w0 = Walk { s, text: Seq::empty() };
        let w = self.at(k, d).s;
        assert(dh_ok(c.suite.dh)) by { reveal(suite_ok); }
        write_next(c, w0, ts, e, k);
        write_keyed(c, w0, ts, e, k);
        size_next(c, keyed(s), ts, k);
        no_second_s(ts, k);
        if keyed(w) {
            let x = next_seal(c, w, c.s.unwrap().public);
            assert(next_seal(c, passed(w, ts[k]), c.s.unwrap().public) == x);
            assert(s.sealed.push(x).skip(s.sealed.len() as int) =~= Seq::empty().push(x));
            j.begun(self.j0, self.event(d), Seq::empty().push(x));
        }
    }

    /// All tokens are written. What is left is the payload: it is refused for its size, or it can be encrypted.
    #[verifier::spinoff_prover]
    pub proof fn at_end(self, j: Journal, d: Draw, text: Bytes, begun: bool)
        requires self.stage(j, self.ts().len() as int, d, text, begun),
        ensures ({
            let w = self.at(self.ts().len() as int, d);
            let size = text.len() + self.payload.len() + if keyed(w.s) { taglen() } else { 0 };
            &&& w.text == text && text.len() <= 200 && w.s.n < 1000 && w.s.pos == self.s().pos
            &&& size > self.room || size > maxmsglen() ==> !begun && j.ready(d) && j.as_before(self.j0) && self.refused(d, Refusal::Input)
        }),
    {
        reveal(Writing::turn); reveal(Writing::stage); reveal(Writing::at); reveal(Writing::refused); reveal(Writing::event); reveal(so_far);
        let c = self.c();
        let s = self.s();
        let ts = self.ts();
        let e = ephemeral(c, d);
        let n = ts.len() as int;
        assert(ts.take(n) =~= ts);
        write_keyed(c, Walk { s, text: Seq::empty() }, ts, e, n);
        write_walking(c, s, ts, e, n);
        if begun { write_could(c, s, self.payload, self.room, d); }
        if message_size(c, s, self.payload.len()) > self.room || message_size(c, s, self.payload.len()) > maxmsglen() {
            write_cannot(c, s, self.payload, self.room, d, Refusal::Input);
        }
    }

    /// The payload is about to be encrypted: the call is recorded, if it was not yet, and this is its last encryption.
    #[verifier::spinoff_prover]
    pub proof fn payload_begins(self, tracked j: &mut Journal, d: Draw, text: Bytes, begun: bool)
        requires
            self.stage(*old(j), self.ts().len() as int, d, text, begun),
            ({
                let size = text.len() + self.payload.len() + if keyed(self.at(self.ts().len() as int, d).s) { taglen() } else { 0 };
                size <= self.room && size <= maxmsglen()
            }),
        ensures ({
            let w = self.at(self.ts().len() as int, d).s;
            let at = self.place(d, self.made(d));
            &&& j.setup() == self.c() && can(self.c(), self.s(), self.event(d)) && j.within(self.j0, self.event(d), self.made(d))
            &&& keyed(w) ==> at.next(*j, next_seal(self.c(), w, self.payload)) && at.made.push(next_seal(self.c(), w, self.payload)) == seals_of(self.c(), self.s(), self.event(d))
            &&& !keyed(w) ==> at.made == seals_of(self.c(), self.s(), self.event(d))
        }),
    {
        reveal(Writing::turn); reveal(Writing::stage); reveal(Writing::at); reveal(Writing::made); reveal(Writing::event); reveal(so_far); reveal(seals_of);
        let c = self.c();
        let s = self.s();
        let ts = self.ts();
        let e = ephemeral(c, d);
        let n = ts.len() as int;
        assert(ts.take(n) =~= ts);
        write_keyed(c, Walk { s, text: Seq::empty() }, ts, e, n);
        last_made(c, s, ts, e, self.payload, d);
        if !begun {
            write_can(c, s, self.payload, self.room, d);
            assert(s.sealed.skip(s.sealed.len() as int) =~= Seq::<Seal>::empty());
            let from = *j;
            j.begin(self.event(d));
            j.begun_from(from, self.j0, self.event(d), seq![]);
        }
        j.begun(self.j0, self.event(d), self.made(d));
    }

    /// With the payload the message is complete: its text, and the state after it.
    pub proof fn ended(self, d: Draw, text: Bytes)
        requires self.turn(), self.at(self.ts().len() as int, d).text == text,
        ensures ({
            let c = self.c();
            let s = self.s();
            let w = self.at(self.ts().len() as int, d);
            let x = encrypt_and_hash(c, w.s, self.payload);
            let n = after_write(c, s, self.payload, d);
            &&& self.event(d) == write_event(c, s, self.payload, self.room, d) && self.event(d).draw == d
            &&& self.event(d).answer == Answer::Octets(text + sealed_text(c, w.s, self.payload))
            &&& w.s.channels == s.channels && w.s.phase == s.phase
            &&& State { pos: s.pos, channels: s.channels, ..n } == x && n.phase == s.phase && n.pos == s.pos + 1
            &&& n.channels == if s.pos + 1 == c.pattern.messages.len() { Some(session::split(x)) } else { None }
            &&& x.rs == w.s.rs && x.re == w.s.re && x.psks == w.s.psks && x.pos == w.s.pos && x.e == w.s.e
        }),
    {
        reveal(Writing::turn); reveal(Writing::at); reveal(Writing::event);
        let ts = self.ts();
        assert(ts.take(ts.len() as int) =~= ts);
        write_walking(self.c(), self.s(), ts, ephemeral(self.c(), d), ts.len() as int);
    }
}

/// What was drawn was drawn for an "e" of the message.
proof fn passed_e(ts: Seq<Token>, k: int, c: Setup, d: Draw)
    requires 0 <= k <= ts.len(), if includes(ts.take(k), Token::E) && c.fixed_e is None { d is Pair } else { d is Not },
    ensures !(d is Not) ==> includes(ts, Token::E) && c.fixed_e is None,
{
    if includes(ts.take(k), Token::E) { let i = choose|i: int| 0 <= i < k && #[trigger] ts.take(k)[i] == Token::E; assert(ts[i] == Token::E); }
}

/// The size of the message is settled at its "s".
proof fn rest_size(c: Setup, s: State, ts: Seq<Token>, e: Pair, i: int, payload: Bytes)
    requires !finished(c, s), ts == present(c, s), message_shaped(ts), 0 <= i < ts.len(), ts[i] is S, keyed_after(c, keyed(s), ts.take(i)),
    ensures message_size(c, s, payload.len()) == tokens_size(c, keyed(s), ts.take(i)) + c.suite.dh.publen + TAGLEN + payload.len() + TAGLEN,
{
    let w = Walk { s, text: Seq::empty() };
    still(c, w, ts, e, i, ts.len() as int);
    size_next(c, keyed(s), ts, i);
    assert(ts.take(ts.len() as int) =~= ts);
}

/// The encryption of the "s" at `i` is the first of the call.
proof fn made_next(c: Setup, s: State, ts: Seq<Token>, e: Pair, i: int, payload: Bytes, d: Draw)
    requires
        !finished(c, s), ts == present(c, s), 0 <= i < ts.len(), ts[i] is S, c.s is Some, e == ephemeral(c, d),
        write_tokens(c, Walk { s, text: Seq::empty() }, ts.take(i), e).s.sealed == s.sealed, keyed(write_tokens(c, Walk { s, text: Seq::empty() }, ts.take(i), e).s),
    ensures seq![next_seal(c, write_tokens(c, Walk { s, text: Seq::empty() }, ts.take(i), e).s, c.s.unwrap().public)].is_prefix_of(after_write(c, s, payload, d).sealed.skip(s.sealed.len() as int)),
{
    let w = Walk { s, text: Seq::empty() };
    let n = ts.len() as int;
    let a = write_tokens(c, w, ts.take(i), e).s;
    let x = next_seal(c, a, c.s.unwrap().public);
    let end = after_write(c, s, payload, d).sealed;
    assert(ts.take(n) =~= ts);
    write_next(c, w, ts, e, i);
    seals_grow(c, w, ts, e, i + 1, n);
    assert(next_seal(c, passed(a, ts[i]), c.s.unwrap().public) == x);
    let b = write_tokens(c, w, ts, e).s.sealed;
    assert(s.sealed.push(x).is_prefix_of(end)) by { assert(s.sealed.push(x) =~= end.subrange(0, s.sealed.len() as int + 1)) by { assert(b =~= end.subrange(0, b.len() as int)); assert forall|k: int| 0 <= k <= s.sealed.len() implies s.sealed.push(x)[k] == end[k] by { assert(b[k] == end.subrange(0, b.len() as int)[k]); assert(s.sealed.push(x)[k] == b.subrange(0, s.sealed.len() as int + 1)[k]); } } }
    assert(s.sealed.is_prefix_of(s.sealed)) by { assert(s.sealed =~= s.sealed.subrange(0, s.sealed.len() as int)); }
    next_made(s.sealed, s.sealed, x, end);
    assert(s.sealed.skip(s.sealed.len() as int).push(x) =~= seq![x]);
}

/// The encryption of the payload is the last one of the call.
proof fn last_made(c: Setup, s: State, ts: Seq<Token>, e: Pair, payload: Bytes, d: Draw)
    requires !finished(c, s), ts == present(c, s), e == ephemeral(c, d),
    ensures ({
        let w = write_tokens(c, Walk { s, text: Seq::empty() }, ts, e).s;
        let n = s.sealed.len() as int;
        let all = after_write(c, s, payload, d).sealed.skip(n);
        &&& s.sealed.is_prefix_of(w.sealed)
        &&& if keyed(w) { w.sealed.skip(n).push(next_seal(c, w, payload)) == all } else { w.sealed.skip(n) == all }
        &&& all.is_prefix_of(all)
    }),
{
    let w0 = Walk { s, text: Seq::empty() };
    let n = s.sealed.len() as int;
    let w = write_tokens(c, w0, ts, e).s;
    write_begins(c, s, ts, e);
    assert(ts.take(ts.len() as int) =~= ts);
    seals_grow(c, w0, ts, e, 0, ts.len() as int);
    let all = after_write(c, s, payload, d).sealed.skip(n);
    assert(all =~= all.subrange(0, all.len() as int));
    if keyed(w) { assert(w.sealed.skip(n).push(next_seal(c, w, payload)) =~= all); }
}

/// Before the first token.
proof fn write_begins(c: Setup, s: State, ts: Seq<Token>, e: Pair)
    ensures
        write_tokens(c, Walk { s, text: Seq::empty() }, ts.take(0), e) == (Walk { s, text: Seq::empty() }), write_fault(c, Walk { s, text: Seq::empty() }, ts.take(0), e) is None,
        tokens_size(c, keyed(s), ts.take(0)) == 0, forall|x: Token| !#[trigger] includes(ts.take(0), x),
{
    assert(ts.take(0) =~= Seq::empty());
}

} // verus!
