//! Sections 7 to 9: message patterns, the 38 handshake patterns, and the psk modifiers. The table of `base` is checked against the
//! text of the specification by scripts/snow/noise_patterns.py.
use vstd::prelude::*;
use Token::*;

verus! {

pub enum Token {
    E, S, Ee, Es, Se, Ss,
    /// "psk", with the number of the modifier that placed it (section 9.4): it names the pre-shared key to use.
    Psk(nat),
}

/// A handshake pattern (section 7.1). The initiator sends the first message, and the parties take turns.
pub struct Handshake {
    /// The public keys of the initiator that the responder knows beforehand, and the other way round.
    pub pre_initiator: Seq<Token>,
    pub pre_responder: Seq<Token>,
    pub messages: Seq<Seq<Token>>,
    /// It is a PSK handshake (section 9.2).
    pub psk: bool,
    /// Only the initiator sends transport messages (section 7.4).
    pub oneway: bool,
}

pub open spec fn interactive(pre_initiator: Seq<Token>, pre_responder: Seq<Token>, messages: Seq<Seq<Token>>) -> Handshake {
    Handshake { pre_initiator, pre_responder, messages, psk: false, oneway: false }
}

pub open spec fn oneway(pre_initiator: Seq<Token>, pre_responder: Seq<Token>, messages: Seq<Seq<Token>>) -> Handshake {
    Handshake { pre_initiator, pre_responder, messages, psk: false, oneway: true }
}

pub enum Name {
    // section 7.4
    N, K, X,
    // section 7.5
    NN, KN, NK, KK, NX, KX, XN, IN, XK, IK, XX, IX,
    // sections 7.6 and 18.1
    NK1, NX1, X1N, X1K, XK1, X1K1, X1X, XX1, X1X1, K1N, K1K, KK1, K1K1, K1X, KX1, K1X1, I1N, I1K, IK1, I1K1, I1X, IX1, I1X1,
}

/// The pattern as the specification prints it: pre-messages of the initiator, of the responder, and the messages.
pub open spec fn base(p: Name) -> Handshake {
    match p {
        Name::N => oneway(seq![], seq![S], seq![seq![E, Es]]),
        Name::K => oneway(seq![S], seq![S], seq![seq![E, Es, Ss]]),
        Name::X => oneway(seq![], seq![S], seq![seq![E, Es, S, Ss]]),
        Name::NN => interactive(seq![], seq![], seq![seq![E], seq![E, Ee]]),
        Name::KN => interactive(seq![S], seq![], seq![seq![E], seq![E, Ee, Se]]),
        Name::NK => interactive(seq![], seq![S], seq![seq![E, Es], seq![E, Ee]]),
        Name::KK => interactive(seq![S], seq![S], seq![seq![E, Es, Ss], seq![E, Ee, Se]]),
        Name::NX => interactive(seq![], seq![], seq![seq![E], seq![E, Ee, S, Es]]),
        Name::KX => interactive(seq![S], seq![], seq![seq![E], seq![E, Ee, Se, S, Es]]),
        Name::XN => interactive(seq![], seq![], seq![seq![E], seq![E, Ee], seq![S, Se]]),
        Name::IN => interactive(seq![], seq![], seq![seq![E, S], seq![E, Ee, Se]]),
        Name::XK => interactive(seq![], seq![S], seq![seq![E, Es], seq![E, Ee], seq![S, Se]]),
        Name::IK => interactive(seq![], seq![S], seq![seq![E, Es, S, Ss], seq![E, Ee, Se]]),
        Name::XX => interactive(seq![], seq![], seq![seq![E], seq![E, Ee, S, Es], seq![S, Se]]),
        Name::IX => interactive(seq![], seq![], seq![seq![E, S], seq![E, Ee, Se, S, Es]]),
        Name::NK1 => interactive(seq![], seq![S], seq![seq![E], seq![E, Ee, Es]]),
        Name::NX1 => interactive(seq![], seq![], seq![seq![E], seq![E, Ee, S], seq![Es]]),
        Name::X1N => interactive(seq![], seq![], seq![seq![E], seq![E, Ee], seq![S], seq![Se]]),
        Name::X1K => interactive(seq![], seq![S], seq![seq![E, Es], seq![E, Ee], seq![S], seq![Se]]),
        Name::XK1 => interactive(seq![], seq![S], seq![seq![E], seq![E, Ee, Es], seq![S, Se]]),
        Name::X1K1 => interactive(seq![], seq![S], seq![seq![E], seq![E, Ee, Es], seq![S], seq![Se]]),
        Name::X1X => interactive(seq![], seq![], seq![seq![E], seq![E, Ee, S, Es], seq![S], seq![Se]]),
        Name::XX1 => interactive(seq![], seq![], seq![seq![E], seq![E, Ee, S], seq![Es, S, Se]]),
        Name::X1X1 => interactive(seq![], seq![], seq![seq![E], seq![E, Ee, S], seq![Es, S], seq![Se]]),
        Name::K1N => interactive(seq![S], seq![], seq![seq![E], seq![E, Ee], seq![Se]]),
        Name::K1K => interactive(seq![S], seq![S], seq![seq![E, Es], seq![E, Ee], seq![Se]]),
        Name::KK1 => interactive(seq![S], seq![S], seq![seq![E], seq![E, Ee, Se, Es]]),
        Name::K1K1 => interactive(seq![S], seq![S], seq![seq![E], seq![E, Ee, Es], seq![Se]]),
        Name::K1X => interactive(seq![S], seq![], seq![seq![E], seq![E, Ee, S, Es], seq![Se]]),
        Name::KX1 => interactive(seq![S], seq![], seq![seq![E], seq![E, Ee, Se, S], seq![Es]]),
        Name::K1X1 => interactive(seq![S], seq![], seq![seq![E], seq![E, Ee, S], seq![Se, Es]]),
        Name::I1N => interactive(seq![], seq![], seq![seq![E, S], seq![E, Ee], seq![Se]]),
        Name::I1K => interactive(seq![], seq![S], seq![seq![E, Es, S], seq![E, Ee], seq![Se]]),
        Name::IK1 => interactive(seq![], seq![S], seq![seq![E, S], seq![E, Ee, Se, Es]]),
        Name::I1K1 => interactive(seq![], seq![S], seq![seq![E, S], seq![E, Ee, Es], seq![Se]]),
        Name::I1X => interactive(seq![], seq![], seq![seq![E, S], seq![E, Ee, S, Es], seq![Se]]),
        Name::IX1 => interactive(seq![], seq![], seq![seq![E, S], seq![E, Ee, Se, S], seq![Es]]),
        Name::I1X1 => interactive(seq![], seq![], seq![seq![E, S], seq![E, Ee, S], seq![Se, Es]]),
    }
}

/// The modifier pskN (section 9.4): "psk0 places a psk token at the beginning of the first handshake message. The modifiers psk1,
/// psk2, etc., place a psk token at the end of the first, second, etc., handshake message." `None`: there is no such message.
pub open spec fn with_psk(h: Handshake, n: nat) -> Option<Handshake> {
    let at = if n == 0 { 0 } else { n - 1 };
    if at >= h.messages.len() { None } else {
        let m = h.messages[at];
        let t = if n == 0 { seq![Psk(0)] + m } else { m.push(Psk(n)) };
        Some(Handshake { messages: h.messages.update(at, t), psk: true, ..h })
    }
}

/// The pattern with its psk modifiers, applied in the order in which they are written.
pub open spec fn patterned(p: Name, psks: Seq<nat>) -> Option<Handshake>
    decreases psks.len(),
{
    if psks.len() == 0 { Some(base(p)) } else {
        match patterned(p, psks.drop_last()) { Some(h) => with_psk(h, psks.last()), None => None }
    }
}

} // verus!
