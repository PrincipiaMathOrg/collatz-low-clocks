import Mathlib

/- Exact multi-tau union e4/e5/e6 d24 deeper: suffix slice.
Fifth staged slice of lean-3cc34ead6b49, deepening
MultiTauGainCardCore, MultiTauIncrementCore and MultiTauPrefixCore.
The exact union computation, larger best-N data, same-pool
split/replay data and concrete F/tau/e instantiation are NOT
established here. This file proves suffix accounting: the full union
is the prefix union together with the suffix union; suffix cardinality
bounds the remaining gain; layers beyond the prefix that are already
covered contribute zero gain; total gain over all layers is at most
the sum of layer cardinalities. Collatz is not proved; neither open
step (noDivergentOrbit, noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.MultiTauSuffixCore

variable {α : Type} [DecidableEq α]

/-- Full union splits as prefix union together with suffix union. -/
theorem union_eq_prefix_union_suffix (F : ℕ → Finset α) (n m : ℕ) :
    (Finset.range (n + m)).biUnion F
      = (Finset.range n).biUnion F
        ∪ (Finset.Ico n (n + m)).biUnion F := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union,
    Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, hxi⟩
    by_cases hin : i < n
    · exact Or.inl ⟨i, hin, hxi⟩
    · exact Or.inr ⟨i, ⟨by omega, hi⟩, hxi⟩
  · rintro (⟨i, hi, hxi⟩ | ⟨i, ⟨hi1, hi2⟩, hxi⟩)
    · exact ⟨i, by omega, hxi⟩
    · exact ⟨i, hi2, hxi⟩

/-- Remaining gain from the suffix is at most the suffix union
cardinality. -/
theorem suffix_gain_le (F : ℕ → Finset α) (n m : ℕ) :
    ((Finset.range (n + m)).biUnion F).card
      ≤ ((Finset.range n).biUnion F).card
        + ((Finset.Ico n (n + m)).biUnion F).card := by
  rw [union_eq_prefix_union_suffix]
  exact Finset.card_union_le _ _

/-- A layer already covered by the prefix contributes zero gain. -/
theorem gain_eq_zero_of_covered (F : ℕ → Finset α) {i : ℕ}
    (h : F i ⊆ (Finset.range i).biUnion F) :
    (F i \ (Finset.range i).biUnion F).card = 0 := by
  rw [Finset.sdiff_eq_empty_iff_subset.mpr h]
  simp

/-- Total union cardinality is at most the sum of layer
cardinalities. -/
theorem union_card_le_sum (F : ℕ → Finset α) (n : ℕ) :
    ((Finset.range n).biUnion F).card
      ≤ ∑ i ∈ Finset.range n, (F i).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsucc : (Finset.range (n + 1)).biUnion F
        = (Finset.range n).biUnion F ∪ F n := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
      constructor
      · rintro ⟨i, hi, hxi⟩
        by_cases hin : i < n
        · exact Or.inl ⟨i, hin, hxi⟩
        · have : i = n := by omega
          exact Or.inr (this ▸ hxi)
      · rintro (⟨i, hi, hxi⟩ | hx)
        · exact ⟨i, by omega, hxi⟩
        · exact ⟨n, by omega, hx⟩
    rw [hsucc, Finset.sum_range_succ]
    have hle := Finset.card_union_le ((Finset.range n).biUnion F) (F n)
    omega

/-- Suffix union over an empty range is empty. -/
theorem suffix_empty (F : ℕ → Finset α) (n : ℕ) :
    (Finset.Ico n n).biUnion F = ∅ := by simp

end CollatzConjecture.MultiTauSuffixCore
