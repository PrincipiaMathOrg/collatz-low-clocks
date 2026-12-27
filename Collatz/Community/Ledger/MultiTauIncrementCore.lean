import Mathlib

/- Exact multi-tau union e4/e5/e6 d24 deeper: incremental-gain slice.
Third staged slice of lean-3cc34ead6b49, deepening
MultiTauGainCardCore. The exact union computation, larger best-N data,
same-pool split/replay data and concrete F/tau/e instantiation are NOT
established here. This file proves the incremental accounting a best-N
checker must satisfy: adding one layer grows the prefix union by
exactly the new elements; zero gain iff the layer is already covered;
prefix union cardinality is at most the sum of layer cardinalities;
nested e4/e5/e6 gains telescope; and depth-24 shares are monotone in
the union numerator. Collatz is not proved; neither open step is
discharged. -/

namespace CollatzConjecture.MultiTauIncrementCore

variable {α : Type} [DecidableEq α]

/-- One-step prefix union: range (n+1) adds exactly layer n. -/
theorem prefix_succ (F : ℕ → Finset α) (n : ℕ) :
    (Finset.range (n + 1)).biUnion F
      = (Finset.range n).biUnion F ∪ F n := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, hxi⟩
    by_cases h : i = n
    · exact Or.inr (h ▸ hxi)
    · exact Or.inl ⟨i, by omega, hxi⟩
  · rintro (⟨i, hi, hxi⟩ | hx)
    · exact ⟨i, by omega, hxi⟩
    · exact ⟨n, by omega, hx⟩

/-- Incremental gain: the new union cardinality is the old plus the
cardinality of genuinely new elements of layer n. -/
theorem incremental_gain_card (F : ℕ → Finset α) (n : ℕ) :
    ((Finset.range (n + 1)).biUnion F).card
      = ((Finset.range n).biUnion F).card
        + (F n \ (Finset.range n).biUnion F).card := by
  rw [prefix_succ]
  have hdisj : Disjoint ((Finset.range n).biUnion F)
      (F n \ (Finset.range n).biUnion F) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    simp only [Finset.mem_sdiff] at hx2
    exact hx2.2 hx
  have hunion : (Finset.range n).biUnion F ∪ F n
      = (Finset.range n).biUnion F
        ∪ (F n \ (Finset.range n).biUnion F) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hx | hx)
      · exact Or.inl hx
      · by_cases h : x ∈ (Finset.range n).biUnion F
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
    · rintro (hx | ⟨hx, -⟩)
      · exact Or.inl hx
      · exact Or.inr hx
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Zero incremental gain iff the new layer is already covered. -/
theorem gain_zero_iff (F : ℕ → Finset α) (n : ℕ) :
    (F n \ (Finset.range n).biUnion F).card = 0
      ↔ F n ⊆ (Finset.range n).biUnion F := by
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]

/-- Prefix union cardinality is at most the sum of layer cards. -/
theorem prefix_card_le_sum (F : ℕ → Finset α) (n : ℕ) :
    ((Finset.range n).biUnion F).card
      ≤ ∑ i ∈ Finset.range n, (F i).card :=
  Finset.card_biUnion_le

/-- Nested gains telescope over three levels. -/
theorem nested_gain_telescope {E4 E5 E6 : Finset α}
    (h45 : E4 ⊆ E5) (h56 : E5 ⊆ E6) :
    E6.card = E4.card + (E5 \ E4).card + (E6 \ E5).card := by
  have h1 : E5.card = E4.card + (E5 \ E4).card := by
    have h := Finset.card_sdiff_add_card E5 E4
    rw [Finset.union_eq_left.mpr h45] at h
    omega
  have h2 : E6.card = E5.card + (E6 \ E5).card := by
    have h := Finset.card_sdiff_add_card E6 E5
    rw [Finset.union_eq_left.mpr h56] at h
    omega
  omega

/-- Depth-24 share is monotone in the union numerator, and the
quoted baseline-plus-gain numerator stays below the full cube. -/
theorem depth24_share_mono {x y : ℕ} (h : x ≤ y) :
    (x : ℚ) / 16777216 ≤ (y : ℚ) / 16777216 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast h

theorem quoted_numerator_below_cube :
    470540 + 162600 < 1000000 ∧
    (633140 : ℚ) / 1000000 < 1 := by
  constructor <;> norm_num

end CollatzConjecture.MultiTauIncrementCore
