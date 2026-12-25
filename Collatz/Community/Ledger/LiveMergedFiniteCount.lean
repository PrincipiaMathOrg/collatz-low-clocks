import Mathlib

namespace CollatzConjecture.LiveMergedFiniteCount

/-- Finite census arithmetic: scanned counts are explicit hypotheses
(Live314 `h < 20000` count 18125, Merged 10827); the scan itself is
not formalized here. -/
theorem merged_card_identities {α : Type*} [DecidableEq α]
    (live merged : Finset α) (hsub : merged ⊆ live)
    (hlive : live.card = 18125) (hmerged : merged.card = 10827) :
    (live \ merged).card = 7298 ∧ merged.card + (live \ merged).card = 18125 := by
  have h : (live \ merged).card = 7298 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hlive, hmerged]
  exact ⟨h, by rw [hmerged, h]⟩

theorem proportion_bounds :
    (10827 : ℚ) / 18125 > 59 / 100 ∧ (10827 : ℚ) / 18125 < 60 / 100 := by
  norm_num

end CollatzConjecture.LiveMergedFiniteCount
