import Mathlib

/- Exact wider F union d24 pool checker data: residual slice.
Fourth staged slice of lean-89ee5620bf04, deepening
WiderFCheckerCore and WiderFInclusionCore. F/tau/e definitions,
helper pool checker data, exact certified/residual mass d24,
overlaps and buyer price are NOT established here. This file proves
the residual accounting a checker must satisfy: four-helper union
bound, residual cardinality bounds, residual empty exactly when the
pool is covered, disjoint-helper union cardinality, union
monotonicity, and depth-24 share bound. Collatz is not proved;
neither open step (noDivergentOrbit, noNontrivialCycle) is
discharged. -/

namespace CollatzConjecture.WiderFResidualCore

variable {α : Type} [DecidableEq α]

/-- Union bound for four helpers. -/
theorem four_helper_union_le (A B C D : Finset α) :
    (A ∪ B ∪ C ∪ D).card ≤ A.card + B.card + C.card + D.card := by
  have h1 := Finset.card_union_le (A ∪ B ∪ C) D
  have h2 := Finset.card_union_le (A ∪ B) C
  have h3 := Finset.card_union_le A B
  omega

/-- Residual after removing the certified union is at most the pool. -/
theorem residual_le_pool (Pool U : Finset α) :
    (Pool \ U).card ≤ Pool.card :=
  Finset.card_le_card Finset.sdiff_subset

/-- Residual is empty exactly when the certified union covers the
pool. -/
theorem residual_empty_iff {Pool U : Finset α} :
    Pool \ U = ∅ ↔ Pool ⊆ U :=
  Finset.sdiff_eq_empty_iff_subset

/-- Disjoint helpers: union cardinality is the sum. -/
theorem disjoint_helper_union_card {A B : Finset α}
    (h : Disjoint A B) :
    (A ∪ B).card = A.card + B.card :=
  Finset.card_union_of_disjoint h

/-- Enlarging a helper cannot shrink the certified union. -/
theorem union_mono_left {A A' B : Finset α} (h : A ⊆ A') :
    A ∪ B ⊆ A' ∪ B :=
  Finset.union_subset_union h (Finset.Subset.refl B)

/-- Fourfold overlap is at most any pairwise overlap. -/
theorem fourfold_overlap_le_pairwise (A B C D : Finset α) :
    (A ∩ B ∩ C ∩ D).card ≤ (A ∩ B).card :=
  Finset.card_le_card (by intro x hx; simp at hx ⊢; tauto)

/-- Depth-24 share bound: a count at most 2^24 has share at most 1. -/
theorem depth24_share_le_one {x : ℕ} (h : x ≤ 2 ^ 24) :
    (x : ℚ) / 2 ^ 24 ≤ 1 := by
  rw [div_le_one (by norm_num : (0 : ℚ) < 2 ^ 24)]
  exact_mod_cast h

/-- Residual plus certified covers the pool count from below when the
certified set is inside the pool (hypothesis form). -/
theorem residual_add_certified_ge {Pool U : Finset α} (hU : U ⊆ Pool) :
    Pool.card ≤ (Pool \ U).card + U.card := by
  have h := Finset.card_union_le (Pool \ U) U
  have hcover : (Pool \ U) ∪ U = Pool := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact hU hx
    · intro hx
      by_cases hxU : x ∈ U
      · exact Or.inr hxU
      · exact Or.inl ⟨hx, hxU⟩
  rw [hcover] at h
  exact h

end CollatzConjecture.WiderFResidualCore
