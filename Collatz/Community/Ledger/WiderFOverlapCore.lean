import Mathlib

/- Exact wider F union d24 pool checker data: overlap slice.
Fifth staged slice of lean-89ee5620bf04, deepening WiderFCheckerCore,
WiderFInclusionCore and WiderFResidualCore. F/tau/e definitions,
helper pool checker data, exact certified/residual mass d24, overlaps
and buyer price are NOT established here. This file proves overlap
accounting a checker must satisfy: two-helper union plus overlap
equals the sum of cardinalities; overlap is at most each helper;
residual shrinks when the certified union grows; adding a helper
inside the existing union does not change the union; certified plus
residual counts the pool when certified lies inside the pool.
Collatz is not proved; neither open step (noDivergentOrbit,
noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.WiderFOverlapCore

variable {α : Type} [DecidableEq α]

/-- Two-helper overlap accounting: union plus overlap equals the sum
of the two cardinalities. -/
theorem union_add_inter (A B : Finset α) :
    (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
  Finset.card_union_add_card_inter A B

/-- Overlap is at most the first helper. -/
theorem inter_le_left (A B : Finset α) :
    (A ∩ B).card ≤ A.card :=
  Finset.card_le_card Finset.inter_subset_left

/-- Overlap is at most the second helper. -/
theorem inter_le_right (A B : Finset α) :
    (A ∩ B).card ≤ B.card :=
  Finset.card_le_card Finset.inter_subset_right

/-- Residual shrinks when the certified union grows. -/
theorem residual_antitone {Pool U V : Finset α} (h : U ⊆ V) :
    Pool \ V ⊆ Pool \ U := by
  intro x hx
  rw [Finset.mem_sdiff] at hx ⊢
  exact ⟨hx.1, fun hxU => hx.2 (h hxU)⟩

/-- Adding a helper already inside the union does not change it. -/
theorem union_absorb {U H : Finset α} (h : H ⊆ U) :
    U ∪ H = U :=
  Finset.union_eq_left.mpr h

/-- Certified inside the pool: certified plus residual counts the
pool. -/
theorem certified_add_residual {Pool U : Finset α} (h : U ⊆ Pool) :
    U.card + (Pool \ U).card = Pool.card := by
  have h1 : (Pool \ U) ∪ U = Pool := Finset.sdiff_union_of_subset h
  have h2 : Disjoint (Pool \ U) U := Finset.disjoint_sdiff.symm
  have h3 := Finset.card_union_of_disjoint h2
  rw [h1] at h3
  omega

/-- Three-helper union bound. -/
theorem three_helper_union_le (A B C : Finset α) :
    (A ∪ B ∪ C).card ≤ A.card + B.card + C.card := by
  have h1 := Finset.card_union_le (A ∪ B) C
  have h2 := Finset.card_union_le A B
  omega

end CollatzConjecture.WiderFOverlapCore
