//! snow/src/error.rs: all error types used by Snow operations.
use vstd::prelude::*;
use vstd::std_specs::convert::FromSpecImpl;
use crate::protocol::Noise::session::Refusal;

verus! {

/// `snow` provides decently detailed errors, exposed as the [`Error`] enum,
/// to allow developers to react to errors in a more actionable way.
pub enum Error {
    /// The noise pattern failed to parse.
    Pattern(PatternProblem),
    /// Initialization failure, at a provided stage.
    Init(InitStage),
    /// Missing prerequisite material.
    Prereq(Prerequisite),
    /// An error in `snow`'s internal state.
    State(StateProblem),
    /// Invalid input.
    Input,
    /// Diffie-Hellman agreement failed.
    Dh,
    /// Decryption failed.
    Decrypt,
    /// RNG failed
    Rng,
}

/// The various stages of initialization used to help identify
/// the specific cause of an `Init` error.
pub enum PatternProblem {
    TooFewParameters,
    TooManyParameters,
    UnsupportedHandshakeType,
    UnsupportedBaseType,
    UnsupportedHashType,
    UnsupportedDhType,
    UnsupportedCipherType,
    InvalidPsk,
    DuplicateModifier,
    UnsupportedModifier,
}

impl FromSpecImpl<PatternProblem> for Error {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(reason: PatternProblem) -> Error { Error::Pattern(reason) }
}

impl From<PatternProblem> for Error {
    fn from(reason: PatternProblem) -> Self {
        Error::Pattern(reason)
    }
}

/// The various stages of initialization used to help identify
/// the specific cause of an `Init` error.
pub enum InitStage {
    ValidateKeyLengths,
    ValidatePskLengths,
    ValidateCipherTypes,
    GetRngImpl,
    GetDhImpl,
    GetCipherImpl,
    GetHashImpl,
    ValidatePskPosition,
    ParameterOverwrite,
}

impl FromSpecImpl<InitStage> for Error {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(reason: InitStage) -> Error { Error::Init(reason) }
}

impl From<InitStage> for Error {
    fn from(reason: InitStage) -> Self {
        Error::Init(reason)
    }
}

/// A prerequisite that may be missing.
pub enum Prerequisite {
    LocalPrivateKey,
    RemotePublicKey,
}

impl FromSpecImpl<Prerequisite> for Error {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(reason: Prerequisite) -> Error { Error::Prereq(reason) }
}

impl From<Prerequisite> for Error {
    fn from(reason: Prerequisite) -> Self {
        Error::Prereq(reason)
    }
}

/// Specific errors in the state machine.
pub enum StateProblem {
    MissingKeyMaterial,
    MissingPsk,
    NotTurnToWrite,
    NotTurnToRead,
    HandshakeNotFinished,
    HandshakeAlreadyFinished,
    OneWay,
    Exhausted,
}

impl FromSpecImpl<StateProblem> for Error {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(reason: StateProblem) -> Error { Error::State(reason) }
}

impl From<StateProblem> for Error {
    fn from(reason: StateProblem) -> Self {
        Error::State(reason)
    }
}

/// The reason the model gives for this error. Only the builder returns the errors that have none.
pub open spec fn refusal(e: Error) -> Option<Refusal> {
    match e {
        Error::State(StateProblem::MissingKeyMaterial) => Some(Refusal::MissingKeyMaterial),
        Error::State(StateProblem::MissingPsk) => Some(Refusal::MissingPsk),
        Error::State(StateProblem::NotTurnToWrite) => Some(Refusal::NotTurnToWrite),
        Error::State(StateProblem::NotTurnToRead) => Some(Refusal::NotTurnToRead),
        Error::State(StateProblem::HandshakeNotFinished) => Some(Refusal::HandshakeNotFinished),
        Error::State(StateProblem::HandshakeAlreadyFinished) => Some(Refusal::HandshakeAlreadyFinished),
        Error::State(StateProblem::OneWay) => Some(Refusal::OneWay),
        Error::State(StateProblem::Exhausted) => Some(Refusal::Exhausted),
        Error::Input => Some(Refusal::Input),
        Error::Dh => Some(Refusal::Dh),
        Error::Decrypt => Some(Refusal::Decrypt),
        Error::Rng => Some(Refusal::Rng),
        _ => None,
    }
}

} // verus!
