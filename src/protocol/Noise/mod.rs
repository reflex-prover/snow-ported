//! The Noise Protocol Framework, revision 34, as one party runs it: `crypto` is section 4, `schedule` what the keys and the
//! handshake hash are functions of, `pattern` sections 7 to 9, `session` the party's state and actions, `safety` what every run
//! guarantees, `ledger` the host's account of what it did. Sources and omissions: docs/ghost-log/snow/spec.md.
pub mod crypto;
pub mod ledger;
pub mod pattern;
pub mod safety;
pub mod schedule;
pub mod session;
pub mod walks;
