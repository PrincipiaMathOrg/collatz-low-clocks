import Mathlib
/- Merger: pair eighth slice. Concrete candidate/meeting NOT established. Abstract pair accounting only.
Collatz not proved; neither open step discharged. -/
namespace CollatzConjecture.MergerPairEighthCore

theorem pair_sum_le {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) : a + b ≤ 2 * B := by omega
theorem pair_max_le {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) : max a b ≤ B := by omega
theorem pair_min_le {a b : ℕ} : min a b ≤ a ∧ min a b ≤ b := ⟨min_le_left a b, min_le_right a b⟩
theorem meeting_gap_nonneg {x y : ℕ} (h : x ≤ y) : x + (y - x) = y := by omega
theorem pair_card_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∩ B).card ≤ A.card ∧ (A ∩ B).card ≤ B.card :=
  ⟨Finset.card_le_card Finset.inter_subset_left,
   Finset.card_le_card Finset.inter_subset_right⟩
end CollatzConjecture.MergerPairEighthCore
