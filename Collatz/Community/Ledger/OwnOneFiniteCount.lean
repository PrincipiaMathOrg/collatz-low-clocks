import Mathlib

namespace CollatzConjecture.OwnOneFiniteCount

/-- Finite census arithmetic: scanned counts are explicit hypotheses
(OwnOne parent `h < 20000` count 9961; Live314 count 18125 from the
companion census part); the scan itself is not formalized here. -/
theorem not_ownone_card {α : Type*} [DecidableEq α]
    (live ownOne : Finset α) (hsub : ownOne ⊆ live)
    (hlive : live.card = 18125) (hown : ownOne.card = 9961) :
    (live \ ownOne).card = 8164 := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hlive, hown]

theorem count_identities :
    18125 - 9961 = 8164 ∧ 9961 + 8164 = 18125 ∧
    (9961 : ℚ) / 18125 > 54 / 100 ∧ (9961 : ℚ) / 18125 < 55 / 100 := by
  norm_num

end CollatzConjecture.OwnOneFiniteCount
