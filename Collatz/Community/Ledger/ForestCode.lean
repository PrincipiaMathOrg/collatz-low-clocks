import Mathlib
import Collatz.Community.Ledger.NativeUpperPathAPI

/-!
# Compact encodings of `NativeUpperPathAPI.Tree` certificates

Large dyadic path forests (hundreds of thousands of leaves) exceed the 100k-character source
limit when written as `Tree` literals. This module decodes a tree from one natural-number literal,
read bit by bit from the least significant end:

* bit `1`: a fork; the left subtree, then the right subtree, follow;
* bit `0`: a leaf; a 4-bit path length `k`, then `k` path codes of `w` bits each.

The decoder is plain structural recursion on a fuel argument (the remaining depth), so
`decide +kernel` evaluates `NativeUpperPathAPI.verify pool f g r h (ForestCode.tree N w fuel)`
directly with the kernel's GMP-accelerated `Nat` operations. Nothing about the decoder needs to be
trusted: any decoding mistake can only make `verify` return `false`.

`verify_fork` joins independently checked subtrees.
-/

namespace CollatzConjecture.ForestCode
open NativeUpperPathAPI (Tree)

/-- The `w`-bit field of `N` starting at bit `p`. -/
def field (N p w : ℕ) : ℕ := (N >>> p) % 2 ^ w

/-- `k` consecutive `w`-bit codes starting at bit `p`. -/
def codes (N w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, p => field N p w :: codes N w k (p + w)

/-- Decode one tree starting at bit `p`; returns the tree and the next unread bit. -/
def dec (N w : ℕ) : ℕ → ℕ → Tree × ℕ
  | 0, p => (.done [], p)
  | fuel + 1, p =>
    if field N p 1 = 1 then
      match dec N w fuel (p + 1) with
      | (l, q) =>
        match dec N w fuel q with
        | (u, q') => (.fork l u, q')
    else
      (.done (codes N w (field N (p + 1) 4) (p + 5)), p + 5 + w * field N (p + 1) 4)

/-- The tree encoded by `N` (code width `w`, depth bound `fuel`). -/
def tree (N w fuel : ℕ) : Tree := (dec N w fuel 0).1

/-- Join two verified subtrees into a verified fork. -/
theorem verify_fork {pool : Array NativeUpperPathAPI.Form} {f g : NativeUpperPathAPI.Form} {r h : ℕ}
    {l u : Tree} (hl : NativeUpperPathAPI.verify pool f g r (h + 1) l = true)
    (hu : NativeUpperPathAPI.verify pool f g (r + 2 ^ h) (h + 1) u = true) :
    NativeUpperPathAPI.verify pool f g r h (.fork l u) = true := by
  change (NativeUpperPathAPI.verify pool f g r (h + 1) l &&
    NativeUpperPathAPI.verify pool f g (r + 2 ^ h) (h + 1) u) = true
  rw [hl, hu]
  all_goals first | rfl | decide | simp

end CollatzConjecture.ForestCode

#print axioms CollatzConjecture.ForestCode.verify_fork
