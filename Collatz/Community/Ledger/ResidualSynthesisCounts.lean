import Mathlib

namespace CollatzConjecture.ResidualSynthesisCounts

/-- Synthesis of scanned finite counts, as explicit hypotheses:
Live314 `h < 20000` 18125, Merged 10827, not Merged 7298, crossed
nontrivial meets 1506. Scan itself not formalized here. -/
theorem synthesis {α : Type*} [DecidableEq α]
    (live merged crossed : Finset α)
    (hmerged_sub : merged ⊆ live) (hcrossed_sub : crossed ⊆ live \ merged)
    (hlive : live.card = 18125) (hmerged : merged.card = 10827)
    (hcrossed : crossed.card = 1506) :
    (live \ merged).card = 7298 ∧
    ((live \ merged) \ crossed).card = 5792 ∧
    merged.card + crossed.card + ((live \ merged) \ crossed).card = 18125 := by
  have h1 : (live \ merged).card = 7298 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hmerged_sub, hlive, hmerged]
  have h2 : ((live \ merged) \ crossed).card = 5792 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hcrossed_sub, h1, hcrossed]
  exact ⟨h1, h2, by rw [hmerged, hcrossed, h2]⟩

end CollatzConjecture.ResidualSynthesisCounts
