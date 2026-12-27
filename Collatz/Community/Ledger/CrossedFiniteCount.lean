import Mathlib

namespace CollatzConjecture.CrossedFiniteCount

/-- Finite census arithmetic: scanned counts are explicit hypotheses
(Live314 not Merged `h < 20000` count 7298, crossed nontrivial meets
1506); the scan itself is not formalized here. -/
theorem not_crossed_card {α : Type*} [DecidableEq α]
    (notMerged crossed : Finset α) (hsub : crossed ⊆ notMerged)
    (hnot : notMerged.card = 7298) (hcross : crossed.card = 1506) :
    (notMerged \ crossed).card = 5792 := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hnot, hcross]

theorem count_identities :
    7298 - 1506 = 5792 ∧ 1506 + 5792 = 7298 ∧
    (1506 : ℚ) / 7298 < 21 / 100 ∧ (5792 : ℚ) / 7298 > 79 / 100 := by
  norm_num

end CollatzConjecture.CrossedFiniteCount
