//! snow/src/utils.rs.
use vstd::prelude::*;

verus! {

/// From octet `n` on, the buffer is as it was.
pub open spec fn rest_kept(out: Seq<u8>, before: Seq<u8>, n: int) -> bool {
    out.len() == before.len() && forall|i: int| n <= i < out.len() ==> #[trigger] out[i] == before[i]
}

/// From octet `n` on, there are only zeros.
pub open spec fn clean(b: Seq<u8>, n: int) -> bool { forall|i: int| n <= i < b.len() ==> #[trigger] b[i] == 0u8 }

/// Toggle is similar to Option, except that even in the Off/"None" case, there is still
/// an owned allocated inner object. This is useful for holding onto pre-allocated objects
/// that can be toggled as enabled.
#[derive(Clone, Copy)]
pub struct Toggle<T> {
    pub inner: T, // [port, T5]
    pub on: bool, // [port, T5]
}

impl<T> Toggle<T> {
    pub fn on(inner: T) -> (r: Self)
        ensures r.inner == inner, r.on,
    {
        Self { inner, on: true }
    }

    pub fn off(inner: T) -> (r: Self)
        ensures r.inner == inner, !r.on,
    {
        Self { inner, on: false }
    }

    pub fn enable(&mut self)
        ensures self.inner == old(self).inner, self.on,
    {
        self.on = true;
    }

    pub fn is_on(&self) -> (r: bool)
        ensures r == self.on,
    {
        self.on
    }

    pub fn get(&self) -> (r: Option<&T>)
        ensures self.on ==> r == Some(&self.inner), !self.on ==> r is None,
    {
        if self.on { Some(&self.inner) } else { None }
    }
}

} // verus!
