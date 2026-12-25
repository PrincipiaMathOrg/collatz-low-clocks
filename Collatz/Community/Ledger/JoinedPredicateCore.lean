import Mathlib

/-!
# Intrinsic joined predicate ray29/ray40: abstract core

Part `lean-769e8b2fa9d0`.  Abstract joined/extension/validity
interface for ray buyer cells: a computable joined predicate
on cells, monotone under cell splitting (extension), whose
truth plus invariance and below-rank hypotheses yields
`Q P (B t)` on the cell (validity), through explicit
interface hypotheses.  Union-find meeting is modelled by a
component-equality predicate: joined iff the two buyer
components meet, and adding helper links or merging equal
labels preserves meeting.

Explicit remaining, not proved here: kelvinleung verifier
encoding/hashes (`n-64f50f5a55`), normalized labels and forced
shortcut steps, `RayLocalContraction.split`/`Cell`/`seven`
identification, recovered-table rate certification for rays
29 and 40, toward `Row314Ray40ThreeGates.open_steps_iff`,
`noNontrivialCycle` and `noDivergentOrbit`.  Collatz is not
proved.
-/

namespace JoinedPredicateCore

/-- Extension interface: joined is preserved under splitting
a cell by one bit, hence under any finite sequence of splits. -/
theorem joined_split_iter {Cell : Type}
    {joined : Cell → Bool} {split : Cell → Bool → Cell}
    (hExt : ∀ s b, joined s = true → joined (split s b) = true)
    (s : Cell) (bits : List Bool) (h : joined s = true) :
    joined (bits.foldl split s) = true := by
  induction bits generalizing s with
  | nil => exact h
  | cons b rest ih =>
      simp only [List.foldl_cons]
      exact ih (s := split s b) (hExt s b h)

/-- Validity interface: joined plus invariance/below-rank
inputs gives `Q` on the cell, through the validity input. -/
theorem validity {Cell : Type} {joined : Cell → Bool}
    {onCellQ : Cell → Prop} {Inv Below : Prop}
    (hValid : ∀ s, Inv → Below → joined s = true → onCellQ s)
    (hInv : Inv) (hBelow : Below) {s : Cell}
    (h : joined s = true) :
    onCellQ s :=
  hValid s hInv hBelow h

/-- Extension plus validity: a joined cell's every split
descendant is valid. -/
theorem split_validity {Cell : Type}
    {joined : Cell → Bool} {split : Cell → Bool → Cell}
    {onCellQ : Cell → Prop} {Inv Below : Prop}
    (hExt : ∀ s b, joined s = true → joined (split s b) = true)
    (hValid : ∀ s, Inv → Below → joined s = true → onCellQ s)
    (hInv : Inv) (hBelow : Below) (s : Cell) (bits : List Bool)
    (h : joined s = true) :
    onCellQ (bits.foldl split s) :=
  hValid _ hInv hBelow (joined_split_iter hExt s bits h)

/-- Union-find meeting model: components are given by a
representative function; the buyer components meet iff their
representatives agree.  Merging (identifying representatives)
preserves meeting. -/
theorem meet_preserved {Label : Type} {rep rep' : Label → Label}
    {x y : Label} (hMeet : rep x = rep y)
    (_hMerge : ∀ a, rep a = rep x → rep' a = rep' x)
    (hMergeY : rep y = rep x → rep' y = rep' x) :
    rep' x = rep' y := by
  exact (hMergeY hMeet.symm).symm

/-- Helper links preserve meeting: if two labels are already
in one component, adding links (coarsening the partition)
keeps them together.  Modelled by a coarsening relation. -/
theorem meet_coarsen {Label : Type}
    {same same' : Label → Label → Prop}
    (hCoarse : ∀ a b, same a b → same' a b)
    {x y : Label} (h : same x y) :
    same' x y :=
  hCoarse x y h

/-- Cell arithmetic: a cell `(r, 2^d)` split by one bit has
modulus `2^(d+1) = 2 * 2^d`; depth-`d` cells number `2^d`. -/
theorem cell_modulus (d : ℕ) :
    2 ^ (d + 1) = 2 * 2 ^ d ∧ (2 : ℕ) ^ 29 = 536870912 ∧
    (2 : ℕ) ^ 40 = 1099511627776 := by
  refine ⟨by ring, by norm_num, by norm_num⟩

/-- Ray buyer form: `B t = A + M * t` and `9 * B t - 1`
affine forms, with `9 * (A + M * t) - 1 = (9 * A - 1) +
(9 * M) * t` over the integers. -/
theorem ray_forms (A M t : ℤ) :
    9 * (A + M * t) - 1 = (9 * A - 1) + (9 * M) * t := by
  ring

end JoinedPredicateCore
