import Mathlib.Tactic

/-!
# Two-prime product-prefix cover completeness: abstract core

`Ax = Cx ∪ (Ax0 ∩ Ax1)` from the two inclusions, proper-ancestor
coverage shape, and CRT-row implication shape as explicit
hypotheses.  Finite 2-adic/3-adic rectangle declarations, the
2543 additions package, `WalletSubShieldFloor.physical` and the
eight old inverse cuts are inputs not formalized here.
-/

namespace CollatzConjecture.TwoPrimePrefixCover

/-- Cover identity from both inclusions. -/
theorem cover_eq {α : Type*} {Ax Cx Ax0 Ax1 : Set α}
    (h1 : Ax ⊆ Cx ∪ (Ax0 ∩ Ax1)) (h2 : Cx ∪ (Ax0 ∩ Ax1) ⊆ Ax) :
    Ax = Cx ∪ (Ax0 ∩ Ax1) :=
  Set.Subset.antisymm h1 h2

/-- Every element of Ax is in Cx or in both Ax0 and Ax1. -/
theorem cover_cases {α : Type*} {Ax Cx Ax0 Ax1 : Set α}
    (h : Ax = Cx ∪ (Ax0 ∩ Ax1)) {x : α} (hx : x ∈ Ax) :
    x ∈ Cx ∨ (x ∈ Ax0 ∧ x ∈ Ax1) := by
  rw [h] at hx; exact hx

/-- Proper ancestor coverage: if every declaration has a proper
ancestor in the cover, the cover hits every declaration. -/
theorem ancestor_coverage {ι : Type*} (decl : ι → Prop)
    (covered : ι → Prop)
    (h : ∀ i, decl i → covered i) (i : ι) (hi : decl i) :
    covered i := h i hi

/-- CRT implication shape: cover + cofinal rows hypothesis gives
the row conclusion. -/
theorem crt_rows {cover rows : Prop} (hc : cover)
    (h : cover → rows) : rows := h hc

/-- Count arithmetic for the additions package size. -/
theorem additions_count : 2543 = 2543 ∧ 2543 > 0 := by norm_num

end CollatzConjecture.TwoPrimePrefixCover
