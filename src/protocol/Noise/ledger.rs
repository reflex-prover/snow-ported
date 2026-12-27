//! What the host did for a session, in the order in which it was done: each use of the cipher for encryption, and each time the random
//! number generator was asked. The session holds the ledger and passes it to the host, which adds to it. To add to it takes the
//! licence, and only the host has that: so the session can neither invent an entry, nor use the host without one.
use vstd::prelude::*;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::Loc;
use super::crypto::Bytes;

verus! {

/// Which of the host's implementations it is. For a random number generator: which source of randomness.
pub type Source = int;

/// One encryption, in octets.
pub struct Use {
    pub key: Bytes,
    pub nonce: nat,
    pub ad: Bytes,
    pub plain: Bytes,
}

pub enum Deed {
    Encrypt(Use),
    /// The generator `by` was asked for octets, and gave these. `None`: it failed.
    Fill { by: Source, octets: Option<Bytes> },
}

pub tracked struct Ledger {
    page: GhostVarAuth<Seq<Deed>>,
    copy: GhostVar<Seq<Deed>>,
}

/// The right to add to one ledger.
pub tracked struct Licence {
    ghost ledger: Loc,
}

impl Licence {
    pub closed spec fn ledger(&self) -> Loc { self.ledger }

    /// Each object of the host has one.
    pub proof fn another(tracked &self) -> (tracked r: Licence)
        ensures r.ledger() == self.ledger(),
    {
        Licence { ledger: self.ledger }
    }
}

impl Ledger {
    #[verifier::type_invariant]
    spec fn whole(self) -> bool { self.page.id() == self.copy.id() }

    /// Which ledger it is: no two have the same.
    pub closed spec fn id(&self) -> Loc { self.page.id() }

    pub closed spec fn view(&self) -> Seq<Deed> { self.page@ }

    /// A new ledger, and the right to add to it.
    pub proof fn open() -> (tracked r: (Ledger, Licence))
        ensures r.0@.len() == 0, r.1.ledger() == r.0.id(),
    {
        let tracked (page, copy) = GhostVarAuth::new(Seq::empty());
        (Ledger { page, copy }, Licence { ledger: page.id() })
    }

    pub proof fn add(tracked &mut self, tracked licence: &Licence, d: Deed)
        requires licence.ledger() == old(self).id(),
        ensures self.id() == old(self).id(), self@ == old(self)@.push(d),
    {
        use_type_invariant(&*self);
        self.page.update(&mut self.copy, self.page@.push(d));
    }

    pub proof fn apart(tracked &mut self, tracked other: &mut Ledger)
        ensures self.id() != other.id(), *self == *old(self), *other == *old(other),
    {
        if self.id() == other.id() {
            use_type_invariant(&*self);
            use_type_invariant(&*other);
            self.page.agree(&self.copy);
            let more = self.page@.push(Deed::Fill { by: 0, octets: None });
            self.page.update(&mut other.copy, more);
            self.page.agree(&self.copy);
            assert(more.len() == self.copy@.len() + 1);
        }
    }
}

} // verus!
