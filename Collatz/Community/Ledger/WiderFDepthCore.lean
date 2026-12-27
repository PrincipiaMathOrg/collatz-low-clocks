import Mathlib
/- Exact wider F union d24: depth slice. Checker definitions, exact
certified/residual mass, overlaps and buyer price are NOT established.
Abstract depth-24 finite accounting only. Collatz not proved; neither
open step discharged. -/
namespace CollatzConjecture.WiderFDepthCore
theorem depth24_share {certified total : ℕ} (h : certified ≤ total) :
    certified ≤ total ∧ total - certified ≤ total := ⟨h, Nat.sub_le _ _⟩
theorem residual_eq_zero_iff {Pool U : Finset α} [DecidableEq α]
    (h : U ⊆ Pool) : Pool \ U = ∅ ↔ U = Pool := by
  constructor
  · intro hdiff
    exact Finset.Subset.antisymm h (Finset.sdiff_eq_empty_iff_subset.mp hdiff)
  · intro heq; simp [heq]
theorem three_overlap_le_union {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A ∩ B ∩ C).card ≤ (A ∪ B ∪ C).card :=
  Finset.card_le_card (by intro x hx; simp at hx ⊢; tauto)
theorem certified_add_residual_eq {α : Type*} [DecidableEq α]
    {Pool U : Finset α} (h : U ⊆ Pool) :
    U.card + (Pool \ U).card = Pool.card := by
  have hcard := Finset.card_sdiff_add_card Pool U
  rw [Finset.union_eq_left.mpr h] at hcard
  omega
theorem depth24_budget {a b : ℕ} (ha : a ≤ 2 ^ 24) (hb : b ≤ 2 ^ 24) :
    a + b ≤ 2 ^ 25 := by
  have h : (2 : ℕ) ^ 25 = 2 ^ 24 + 2 ^ 24 := by ring
  rw [h]; exact Nat.add_le_add ha hb
end CollatzConjecture.WiderFDepthCore
