import Mathlib

namespace CollatzConjecture.ResidualCensusCount

/-- Finite census arithmetic: the scanned counts are explicit
hypotheses (Live314 `h < 20000` count 18125, Merged count 10827);
the scan itself is not formalized here. -/
theorem not_merged_card {α : Type*} [DecidableEq α] (live merged : Finset α)
    (hsub : merged ⊆ live) (hlive : live.card = 18125)
    (hmerged : merged.card = 10827) :
    (live \ merged).card = 7298 := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hlive, hmerged]

theorem count_identities :
    18125 - 10827 = 7298 ∧ 10827 + 7298 = 18125 ∧
    (7298 : ℚ) / 18125 < 41 / 100 ∧ (10827 : ℚ) / 18125 > 59 / 100 := by
  norm_num

end CollatzConjecture.ResidualCensusCount
