//! snow/src/params/patterns.rs: the handshake patterns, their messages, and the modifiers.
use vstd::prelude::*;
use super::super::error::{Error, PatternProblem};
use crate::protocol::Noise::pattern::{self as noise, base, patterned, with_psk, Handshake, Name};

verus! {

#[derive(Copy, Clone)]
pub enum DhToken {
    Ee,
    Es,
    Se,
    Ss,
}

/// The tokens which describe patterns involving DH calculations.
#[derive(Copy, Clone)]
pub enum Token {
    E,
    S,
    Dh(DhToken),
    Psk(u8),
}

/// The token of the specification.
pub open spec fn token(t: Token) -> noise::Token {
    match t {
        Token::E => noise::Token::E,
        Token::S => noise::Token::S,
        Token::Dh(DhToken::Ee) => noise::Token::Ee,
        Token::Dh(DhToken::Es) => noise::Token::Es,
        Token::Dh(DhToken::Se) => noise::Token::Se,
        Token::Dh(DhToken::Ss) => noise::Token::Ss,
        Token::Psk(n) => noise::Token::Psk(n as nat),
    }
}

pub open spec fn tokens(ts: Seq<Token>) -> Seq<noise::Token> { Seq::new(ts.len(), |i: int| token(ts[i])) }

pub open spec fn messages(ms: Seq<Vec<Token>>) -> Seq<Seq<noise::Token>> { Seq::new(ms.len(), |i: int| tokens(ms[i]@)) }

// [port, T3] `pattern_enum!`
#[derive(Copy, Clone)]
pub enum HandshakePattern {
    // 7.4. One-way handshake patterns
    N, X, K,

    // 7.5. Interactive handshake patterns (fundamental)
    NN, NK, NX, XN, XK, XX, KN, KK, KX, IN, IK, IX,

    // 7.6. Interactive handshake patterns (deferred)
    NK1, NX1, X1N, X1K, XK1, X1K1, X1X, XX1, X1X1, K1N, K1K, KK1, K1K1, K1X,
    KX1, K1X1, I1N, I1K, IK1, I1K1, I1X, IX1, I1X1
}

/// The pattern of the specification.
pub open spec fn name_of(p: HandshakePattern) -> Name {
    match p {
        HandshakePattern::N => Name::N,
        HandshakePattern::X => Name::X,
        HandshakePattern::K => Name::K,
        HandshakePattern::NN => Name::NN,
        HandshakePattern::NK => Name::NK,
        HandshakePattern::NX => Name::NX,
        HandshakePattern::XN => Name::XN,
        HandshakePattern::XK => Name::XK,
        HandshakePattern::XX => Name::XX,
        HandshakePattern::KN => Name::KN,
        HandshakePattern::KK => Name::KK,
        HandshakePattern::KX => Name::KX,
        HandshakePattern::IN => Name::IN,
        HandshakePattern::IK => Name::IK,
        HandshakePattern::IX => Name::IX,
        HandshakePattern::NK1 => Name::NK1,
        HandshakePattern::NX1 => Name::NX1,
        HandshakePattern::X1N => Name::X1N,
        HandshakePattern::X1K => Name::X1K,
        HandshakePattern::XK1 => Name::XK1,
        HandshakePattern::X1K1 => Name::X1K1,
        HandshakePattern::X1X => Name::X1X,
        HandshakePattern::XX1 => Name::XX1,
        HandshakePattern::X1X1 => Name::X1X1,
        HandshakePattern::K1N => Name::K1N,
        HandshakePattern::K1K => Name::K1K,
        HandshakePattern::KK1 => Name::KK1,
        HandshakePattern::K1K1 => Name::K1K1,
        HandshakePattern::K1X => Name::K1X,
        HandshakePattern::KX1 => Name::KX1,
        HandshakePattern::K1X1 => Name::K1X1,
        HandshakePattern::I1N => Name::I1N,
        HandshakePattern::I1K => Name::I1K,
        HandshakePattern::IK1 => Name::IK1,
        HandshakePattern::I1K1 => Name::I1K1,
        HandshakePattern::I1X => Name::I1X,
        HandshakePattern::IX1 => Name::IX1,
        HandshakePattern::I1X1 => Name::I1X1,
    }
}

/// The party sends its static key, or the other party knows it beforehand.
pub open spec fn has_static(h: Handshake, initiator: bool) -> bool {
    ||| (if initiator { h.pre_initiator } else { h.pre_responder }).len() > 0
    ||| exists|i: int| 0 <= i < h.messages.len() && (i % 2 == 0) == initiator && sends_static(#[trigger] h.messages[i])
}

pub open spec fn sends_static(ts: Seq<noise::Token>) -> bool { exists|k: int| 0 <= k < ts.len() && #[trigger] ts[k] is S }

proof fn short(ts: Seq<noise::Token>)
    requires ts.len() <= 5,
    ensures sends_static(ts) == {
        ||| ts.len() > 0 && ts[0] is S
        ||| ts.len() > 1 && ts[1] is S
        ||| ts.len() > 2 && ts[2] is S
        ||| ts.len() > 3 && ts[3] is S
        ||| ts.len() > 4 && ts[4] is S
    },
{
}

/// The patterns in which the initiator, or the responder, has no static key.
#[verifier::spinoff_prover]
proof fn statics(p: Name)
    ensures
        has_static(base(p), true) == !(p is N || p is NN || p is NK || p is NX || p is NK1 || p is NX1),
        has_static(base(p), false) == !(p is NN || p is XN || p is KN || p is IN || p is X1N || p is K1N || p is I1N),
{
    let ms = base(p).messages;
    assert(1 <= ms.len() <= 4);
    assert forall|i: int| 0 <= i < ms.len() implies (#[trigger] ms[i]).len() <= 5 by {}
    short(ms[0]);
    if ms.len() > 1 { short(ms[1]); }
    if ms.len() > 2 { short(ms[2]); }
    if ms.len() > 3 { short(ms[3]); }
    assert(has_static(base(p), true) == (base(p).pre_initiator.len() > 0 || sends_static(ms[0]) || ms.len() > 2 && sends_static(ms[2])));
    assert(has_static(base(p), false) == (base(p).pre_responder.len() > 0 || ms.len() > 1 && sends_static(ms[1]) || ms.len() > 3 && sends_static(ms[3])));
}

impl HandshakePattern {
    /// If the protocol is one-way only
    pub fn is_oneway(self) -> (r: bool)
        ensures r == base(name_of(self)).oneway,
    {
        matches!(self, N | X | K)
    }

    /// Whether this pattern requires a long-term static key.
    #[verifier::spinoff_prover]
    pub fn needs_local_static_key(self, initiator: bool) -> (r: bool)
        ensures r == has_static(base(name_of(self)), initiator),
    {
        proof { statics(name_of(self)); }
        if initiator {
            !matches!(self, N | NN | NK | NX | NK1 | NX1)
        } else {
            !matches!(self, NN | XN | KN | IN | X1N | K1N | I1N)
        }
    }

    /// Whether this pattern demands a remote public key pre-message.
    pub fn need_known_remote_pubkey(self, initiator: bool) -> (r: bool)
        ensures r == ((if initiator { base(name_of(self)).pre_responder } else { base(name_of(self)).pre_initiator }).len() > 0),
    {
        if initiator {
            matches!(
                self,
                N | K | X | NK | XK | KK | IK | NK1 | X1K | XK1 | X1K1 | K1K | KK1 | K1K1 | I1K | IK1 | I1K1
            )
        } else {
            matches!(
                self,
                K | KN | KK | KX | K1N | K1K | KK1 | K1K1 | K1X | KX1 | K1X1
            )
        }
    }
}

/// A modifier applied to the base pattern.
#[derive(Copy, Clone)]
pub enum HandshakeModifier {
    /// Insert a PSK to mix at the associated position
    Psk(u8),

    /// Modify the base pattern to its "fallback" form
    Fallback,
}

/// Handshake modifiers that will be used during key exchange handshake.
pub struct HandshakeModifierList {
    /// List of parsed modifiers.
    pub list: Vec<HandshakeModifier>,
}

/// The pattern/modifier combination choice (no primitives specified)
/// for a full noise protocol definition.
pub struct HandshakeChoice {
    /// The base pattern itself
    pub pattern: HandshakePattern,

    /// The modifier(s) requested for the base pattern
    pub modifiers: HandshakeModifierList,
}

/// The pattern with these modifiers. `None`: there is no such pattern, or none that snow supports.
pub open spec fn modified(p: Name, mods: Seq<HandshakeModifier>) -> Option<Handshake>
    decreases mods.len(),
{
    if mods.len() == 0 { Some(base(p)) } else {
        match (modified(p, mods.drop_last()), mods.last()) {
            (Some(h), HandshakeModifier::Psk(n)) => with_psk(h, n as nat),
            _ => None,
        }
    }
}

/// Why there is none: the first modifier that cannot be applied is not supported, or it is a psk with no message to go with.
pub open spec fn problem(p: Name, mods: Seq<HandshakeModifier>) -> Option<PatternProblem>
    decreases mods.len(),
{
    if mods.len() == 0 { None } else {
        match (problem(p, mods.drop_last()), mods.last()) {
            (Some(q), _) => Some(q),
            (None, HandshakeModifier::Fallback) => Some(PatternProblem::UnsupportedModifier),
            (None, HandshakeModifier::Psk(_)) => if modified(p, mods) is None { Some(PatternProblem::InvalidPsk) } else { None },
        }
    }
}

pub open spec fn has_psk(mods: Seq<HandshakeModifier>) -> bool { exists|i: int| 0 <= i < mods.len() && #[trigger] mods[i] is Psk }

impl HandshakeChoice {
    /// The handshake pattern of the specification that is chosen.
    pub open spec fn chosen(self) -> Option<Handshake> { modified(name_of(self.pattern), self.modifiers.list@) }

    pub open spec fn problem(self) -> Option<PatternProblem> { problem(name_of(self.pattern), self.modifiers.list@) }

    /// Whether the handshake choice includes one or more PSK modifiers.
    pub fn is_psk(&self) -> (r: bool)
        ensures r == has_psk(self.modifiers.list@),
    {
        let mut i = 0; // [port, T2]
        while i < self.modifiers.list.len() // [port, T2]
            invariant forall|k: int| 0 <= k < i ==> !(#[trigger] self.modifiers.list@[k] is Psk),
            decreases self.modifiers.list.len() - i,
        {
            if let HandshakeModifier::Psk(_) = self.modifiers.list[i] { // [port, T2]
                return true;
            }
            i += 1; // [port, T2]
        }
        false
    }
}

pub type PremessagePatterns = &'static [Token];
pub type MessagePatterns = Vec<Vec<Token>>;

/// The defined token patterns for a given handshake.
///
/// See: <https://noiseprotocol.org/noise.html#handshake-patterns>
pub struct HandshakeTokens {
    pub premsg_pattern_i: PremessagePatterns,
    pub premsg_pattern_r: PremessagePatterns,
    pub msg_patterns: MessagePatterns,
}

use self::{DhToken::*, HandshakePattern::*, Token::*};

pub type Patterns = (PremessagePatterns, PremessagePatterns, MessagePatterns);

/// These are the pre-messages and the messages of `h`.
pub open spec fn written_out(p: Patterns, h: Handshake) -> bool {
    tokens(p.0@) == h.pre_initiator && tokens(p.1@) == h.pre_responder && messages(p.2@) == h.messages
}

// [port, T6] `TryFrom` as a function
impl HandshakeTokens {
    #[verifier::spinoff_prover]
    pub fn try_from(handshake: &HandshakeChoice) -> (r: Result<Self, Error>)
        ensures match r {
            Ok(t) => handshake.chosen() matches Some(h) && written_out((t.premsg_pattern_i, t.premsg_pattern_r, t.msg_patterns), h),
            Err(e) => handshake.chosen() is None && e is Pattern && handshake.problem() == Some(e->Pattern_0),
        },
    {
        let mut patterns: Patterns = match handshake.pattern {
            N  => (
                &[],
                &[S],
                vec![vec![E, Dh(Es)]]
            ),
            K  => (
                &[S],
                &[S],
                vec![vec![E, Dh(Es), Dh(Ss)]]
            ),
            X  => (
                &[],
                &[S],
                vec![vec![E, Dh(Es), S, Dh(Ss)]]
            ),
            NN => (
                &[],
                &[],
                vec![vec![E], vec![E, Dh(Ee)]]
            ),
            NK => (
                &[],
                &[S],
                vec![vec![E, Dh(Es)], vec![E, Dh(Ee)]]
            ),
            NX => (
                &[],
                &[],
                vec![vec![E], vec![E, Dh(Ee), S, Dh(Es)]]
            ),
            XN => (
                &[],
                &[],
                vec![vec![E], vec![E, Dh(Ee)], vec![S, Dh(Se)]]
            ),
            XK => (
                &[],
                &[S],
                vec![vec![E, Dh(Es)], vec![E, Dh(Ee)], vec![S, Dh(Se)]]
            ),
            XX => (
                &[],
                &[],
                vec![vec![E], vec![E, Dh(Ee), S, Dh(Es)], vec![S, Dh(Se)]],
            ),
            KN => (
                &[S],
                &[],
                vec![vec![E], vec![E, Dh(Ee), Dh(Se)]],
            ),
            KK => (
                &[S],
                &[S],
                vec![vec![E, Dh(Es), Dh(Ss)], vec![E, Dh(Ee), Dh(Se)]],
            ),
            KX => (
                &[S],
                &[],
                vec![vec![E], vec![E, Dh(Ee), Dh(Se), S, Dh(Es)]],
            ),
            IN => (
                &[],
                &[],
                vec![vec![E, S], vec![E, Dh(Ee), Dh(Se)]],
            ),
            IK => (
                &[],
                &[S],
                vec![vec![E, Dh(Es), S, Dh(Ss)], vec![E, Dh(Ee), Dh(Se)]],
            ),
            IX => (
                &[],
                &[],
                vec![vec![E, S], vec![E, Dh(Ee), Dh(Se), S, Dh(Es)]],
            ),
            NK1 => (
                &[],
                &[S],
                vec![vec![E], vec![E, Dh(Ee), Dh(Es)]],
            ),
            NX1 => (
                &[],
                &[],
                vec![vec![E], vec![E, Dh(Ee), S], vec![Dh(Es)]]
            ),
            X1N => (
                &[],
                &[],
                vec![vec![E], vec![E, Dh(Ee)], vec![S], vec![Dh(Se)]]
            ),
            X1K => (
                &[],
                &[S],
                vec![vec![E, Dh(Es)], vec![E, Dh(Ee)], vec![S], vec![Dh(Se)]]
            ),
            XK1 => (
                &[],
                &[S],
                vec![vec![E], vec![E, Dh(Ee), Dh(Es)], vec![S, Dh(Se)]]
            ),
            X1K1 => (
                &[],
                &[S],
                vec![vec![E], vec![E, Dh(Ee), Dh(Es)], vec![S], vec![Dh(Se)]]
            ),
            X1X => (
                &[],
                &[],
                vec![vec![E], vec![E, Dh(Ee), S, Dh(Es)], vec![S], vec![Dh(Se)]],
            ),
            XX1 => (
                &[],
                &[],
                vec![vec![E], vec![E, Dh(Ee), S], vec![Dh(Es), S, Dh(Se)]],
            ),
            X1X1 => (
                &[],
                &[],
                vec![vec![E], vec![E, Dh(Ee), S], vec![Dh(Es), S], vec![Dh(Se)]],
            ),
            K1N => (
                &[S],
                &[],
                vec![vec![E], vec![E, Dh(Ee)], vec![Dh(Se)]],
            ),
            K1K => (
                &[S],
                &[S],
                vec![vec![E, Dh(Es)], vec![E, Dh(Ee)], vec![Dh(Se)]],
            ),
            KK1 => (
                &[S],
                &[S],
                vec![vec![E], vec![E, Dh(Ee), Dh(Se), Dh(Es)]],
            ),
            K1K1 => (
                &[S],
                &[S],
                vec![vec![E], vec![E, Dh(Ee), Dh(Es)], vec![Dh(Se)]],
            ),
            K1X => (
                &[S],
                &[],
                vec![vec![E], vec![E, Dh(Ee), S, Dh(Es)], vec![Dh(Se)]],
            ),
            KX1 => (
                &[S],
                &[],
                vec![vec![E], vec![E, Dh(Ee), Dh(Se), S], vec![Dh(Es)]],
            ),
            K1X1 => (
                &[S],
                &[],
                vec![vec![E], vec![E, Dh(Ee), S], vec![Dh(Se), Dh(Es)]],
            ),
            I1N => (
                &[],
                &[],
                vec![vec![E, S], vec![E, Dh(Ee)], vec![Dh(Se)]],
            ),
            I1K => (
                &[],
                &[S],
                vec![vec![E, Dh(Es), S], vec![E, Dh(Ee)], vec![Dh(Se)]],
            ),
            IK1 => (
                &[],
                &[S],
                vec![vec![E, S], vec![E, Dh(Ee), Dh(Se), Dh(Es)]],
            ),
            I1K1 => (
                &[],
                &[S],
                vec![vec![E, S], vec![E, Dh(Ee), Dh(Es)], vec![Dh(Se)]],
            ),
            I1X => (
                &[],
                &[],
                vec![vec![E, S], vec![E, Dh(Ee), S, Dh(Es)], vec![Dh(Se)]],
            ),
            IX1 => (
                &[],
                &[],
                vec![vec![E, S], vec![E, Dh(Ee), Dh(Se), S], vec![Dh(Es)]],
            ),
            I1X1 => (
                &[],
                &[],
                vec![vec![E, S], vec![E, Dh(Ee), S], vec![Dh(Se), Dh(Es)]],
            ),
        };
        let ghost p = name_of(handshake.pattern);
        let ghost mods = handshake.modifiers.list@;
        proof {
            assert(tokens(patterns.0@) =~= base(p).pre_initiator);
            assert(tokens(patterns.1@) =~= base(p).pre_responder);
            assert(messages(patterns.2@) =~~= base(p).messages);
            assert(mods.take(0) =~= Seq::empty());
        }

        let mut i = 0; // [port, T2]
        while i < handshake.modifiers.list.len() // [port, T2]
            invariant
                i <= mods.len(), mods == handshake.modifiers.list@, p == name_of(handshake.pattern),
                modified(p, mods.take(i as int)) matches Some(h) && written_out(patterns, h), problem(p, mods.take(i as int)) is None,
            decreases mods.len() - i,
        {
            proof { assert(mods.take(i + 1).drop_last() =~= mods.take(i as int)); }
            match handshake.modifiers.list[i] { // [port, T2]
                HandshakeModifier::Psk(n) => match apply_psk_modifier(&mut patterns, n, Ghost(modified(p, mods.take(i as int)).unwrap())) { // [port, T4]
                    Ok(()) => {},
                    Err(e) => {
                        proof { stays_none(p, mods, i + 1, PatternProblem::InvalidPsk); }
                        return Err(e);
                    },
                },
                HandshakeModifier::Fallback => {
                    proof { stays_none(p, mods, i + 1, PatternProblem::UnsupportedModifier); }
                    return Err(PatternProblem::UnsupportedModifier.into());
                },
            }
            i += 1; // [port, T2]
        }
        proof { assert(mods.take(i as int) =~= mods); }

        Ok(HandshakeTokens {
            premsg_pattern_i: patterns.0,
            premsg_pattern_r: patterns.1,
            msg_patterns: patterns.2,
        })
    }
}

/// A pattern with modifiers is one of the specification's, and a PSK handshake if one of them is a psk.
pub proof fn with_psk_flag(p: Name, mods: Seq<HandshakeModifier>)
    requires modified(p, mods) is Some,
    ensures
        modified(p, mods).unwrap().psk == has_psk(mods), modified(p, mods).unwrap().oneway == base(p).oneway,
        modified(p, mods).unwrap().pre_initiator == base(p).pre_initiator, modified(p, mods).unwrap().pre_responder == base(p).pre_responder,
        exists|psks: Seq<nat>| #[trigger] patterned(p, psks) == modified(p, mods),
    decreases mods.len(),
{
    if mods.len() == 0 {
        assert(patterned(p, Seq::empty()) == modified(p, mods));
    } else {
        let few = mods.drop_last();
        with_psk_flag(p, few);
        let psks = choose|psks: Seq<nat>| #[trigger] patterned(p, psks) == modified(p, few);
        let n = mods.last()->Psk_0 as nat;
        assert(psks.push(n).drop_last() =~= psks);
        assert(patterned(p, psks.push(n)) == modified(p, mods));
        assert(mods[mods.len() - 1] is Psk);
    }
}

/// There is a pattern if and only if there is no problem.
pub proof fn no_problem(p: Name, mods: Seq<HandshakeModifier>)
    ensures problem(p, mods) is None == modified(p, mods) is Some,
    decreases mods.len(),
{
    if mods.len() > 0 { no_problem(p, mods.drop_last()); }
}

proof fn stays_none(p: Name, mods: Seq<HandshakeModifier>, k: int, q: PatternProblem)
    requires 0 <= k <= mods.len(), modified(p, mods.take(k)) is None, problem(p, mods.take(k)) == Some(q),
    ensures modified(p, mods) is None, problem(p, mods) == Some(q),
    decreases mods.len() - k,
{
    if k < mods.len() {
        assert(mods.take(k + 1).drop_last() =~= mods.take(k));
        stays_none(p, mods, k + 1, q);
    } else {
        assert(mods.take(k) =~= mods);
    }
}

/// Given our PSK modifier, we inject the token at the appropriate place.
fn apply_psk_modifier(patterns: &mut Patterns, n: u8, Ghost(h): Ghost<Handshake>) -> (r: Result<(), Error>)
    requires written_out(*old(patterns), h),
    ensures match r {
        Ok(()) => with_psk(h, n as nat) matches Some(g) && written_out(*patterns, g),
        Err(e) => with_psk(h, n as nat) is None && e == Error::Pattern(PatternProblem::InvalidPsk),
    },
{
    let ghost before = patterns.2@;
    let ghost at = if n == 0 { 0int } else { n - 1 };
    let tokens = patterns
        .2
        .get_mut(usize::from(n).saturating_sub(1))
        .ok_or(Error::Pattern(PatternProblem::InvalidPsk))?;
    if n == 0 {
        tokens.insert(0, Token::Psk(n));
    } else {
        tokens.push(Token::Psk(n));
    }
    proof {
        assert(h.messages[at] == self::tokens(before[at]@));
        assert(messages(patterns.2@) =~~= with_psk(h, n as nat).unwrap().messages);
    }
    Ok(())
}

} // verus!
