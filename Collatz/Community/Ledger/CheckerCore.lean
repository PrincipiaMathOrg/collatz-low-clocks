/-!
# Checker core: cover trees, indexed scans and chains

Definitions only, with no imports, so that a data file can evaluate a certificate without
loading Mathlib. The soundness theorems are in `Collatz.Community.Ledger.CheckerSound`.

A ledger-wide survey (December 2026) found the same three Boolean checkers written again in
file after file, each with its own soundness induction:

* a *cover tree* that splits a residue class in two or three and tests the leaves
  (`gSafe`, `nSafe`, `accepts`, `Partition.valid`, `Tree.check`, `verify`, `validTree`, …);
* a *scan* of consecutive indices, or of a list with its positions
  (`scan`, `chkRange`, `window`, `check header`, `cn`, `ck`, …);
* a *chain* of links that each preserve a relation (`earlySignedCheck`, `check pool`, …).

`SplitTree.check`, `allFrom`, `allIdx` and `chainCheck` are those three shapes with the
use-case specific part passed in as a parameter. Every definition is by structural recursion
and uses only `Nat` operations, so it evaluates under `decide +kernel` like the checkers it
replaces.
-/

namespace CollatzConjecture.Checker

/-! ## Cover trees -/

/-- A cover tree. A leaf carries its certificate; an inner node splits a class into two or
three subclasses. -/
inductive SplitTree (L : Type) where
  | leaf (x : L)
  | two (l r : SplitTree L)
  | three (l m r : SplitTree L)

/-- How a class index splits into two and into three subclasses. -/
structure Splitter (ι : Type) where
  two : ι → ι × ι
  three : ι → ι × ι × ι

/-- Accept a tree at a class: every leaf passes `leaf` at the class it is reached with. -/
def SplitTree.check {ι L : Type} (S : Splitter ι) (leaf : L → ι → Bool) : SplitTree L → ι → Bool
  | .leaf x, i => leaf x i
  | .two l r, i => l.check S leaf (S.two i).1 && r.check S leaf (S.two i).2
  | .three l m r, i =>
    l.check S leaf (S.three i).1 && m.check S leaf (S.three i).2.1 &&
      r.check S leaf (S.three i).2.2

/-- The class `(a, s)` is the progression `a + s * k`. Its halves are `(a, 2 * s)` and
`(a + s, 2 * s)`; its thirds are `(a, 3 * s)`, `(a + s, 3 * s)` and `(a + 2 * s, 3 * s)`. -/
def Splitter.affine : Splitter (Nat × Nat) where
  two p := ((p.1, 2 * p.2), (p.1 + p.2, 2 * p.2))
  three p := ((p.1, 3 * p.2), (p.1 + p.2, 3 * p.2), (p.1 + 2 * p.2, 3 * p.2))

/-- The class `(r, h)` is the progression `r + 2 ^ h * k`. Its halves are `(r, h + 1)` and
`(r + 2 ^ h, h + 1)`. It has no thirds: a ternary node repeats the class. -/
def Splitter.dyadic : Splitter (Nat × Nat) where
  two p := ((p.1, p.2 + 1), (p.1 + 2 ^ p.2, p.2 + 1))
  three p := (p, p, p)

/-! ## Scans -/

/-- `p lo && p (lo + 1) && … && p (lo + n - 1)`, without building a list. -/
def allFrom (p : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | lo, n + 1 => p lo && allFrom p (lo + 1) n

/-- `p i x₀ && p (i + 1) x₁ && …` over a list, each entry tested with its position. -/
def allIdx {α : Type} (p : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | i, x :: xs => p i x && allIdx p (i + 1) xs

/-- Separately evaluated facts `f base = true`, …, `f (base + n - 1) = true`, as one
proposition that a tuple of `decide` proofs inhabits. -/
def RangeFacts (f : Nat → Bool) (base : Nat) : Nat → Prop
  | 0 => True
  | n + 1 => f (base + n) = true ∧ RangeFacts f base n

/-! ## Chains -/

/-- Follow a list of steps from a state: every step passes `link` and moves the state by
`next`; the last state passes `close`. -/
def chainCheck {σ τ : Type} (link : σ → τ → Bool) (next : σ → τ → σ) (close : σ → Bool) :
    σ → List τ → Bool
  | s, [] => close s
  | s, t :: ts => link s t && chainCheck link next close (next s t) ts

#print axioms SplitTree.check
#print axioms Splitter.affine
#print axioms Splitter.dyadic
#print axioms allFrom
#print axioms allIdx
#print axioms RangeFacts
#print axioms chainCheck

end CollatzConjecture.Checker
