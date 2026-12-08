import Collatz.Ledger.TriplingShallowSecondary
import Collatz.Ledger.TriplingShallowLongReturn
import Collatz.Ledger.TriplingShallowEvenBand

namespace CollatzConjecture

/-- Pay for the first shallow blocked class while preserving earlier charges. -/
noncomputable def shallowAdaptiveTriplingWeight (b : ℕ) : ℕ :=
  if b % 16 = 9 then 1048576 * b else deepAdaptiveTriplingWeight b

theorem shallowAdaptiveTriplingWeight_compatible :
    TriplingRaisedWeightCompatible shallowAdaptiveTriplingWeight :=
  triplingShallowReturn_weight_compatible deepAdaptiveTriplingWeight_compatible

theorem deepAdaptiveTriplingWeight_le_shallowAdaptive (b : ℕ) :
    deepAdaptiveTriplingWeight b ≤ shallowAdaptiveTriplingWeight b := by
  unfold shallowAdaptiveTriplingWeight
  split_ifs
  · exact deepAdaptiveTriplingWeight_compatible.2.1 b
  · exact le_rfl

private theorem shallowAdaptive_price {b : ℕ} (hb : b % 16 = 9) :
    1048576 * b ≤ shallowAdaptiveTriplingWeight b := by
  simp [shallowAdaptiveTriplingWeight, hb]

/-- The families handled by the shared weight, including the secondary returns. -/
def TriplingShallowAdaptiveCovered (b : ℕ) : Prop :=
  ExtendedTriplingCovered b ∨ TriplingFreePhaseBase b ∨ b % 2359296 = 718831 ∨
  TriplingAdditionalMinusTwentySixCovered b ∨ TriplingMinusTwentySixTerminalCovered b ∨
  TriplingRationalAttachmentCovered b ∨ TriplingMinusSeventeenSecondReturn b ∨
  (274877906944 ∣ 3 * b + 1) ∨ b % 576 = 217 ∨
  TriplingShallowSecondaryFree b ∨ TriplingShallowSecondaryLong b ∨ b % 4608 = 505

/-- The shallow exclusions hold for every compatible increase of the rank. -/
theorem collatz_of_shallowAdaptiveTriplingComplementWith {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) (hge : ∀ b, shallowAdaptiveTriplingWeight b ≤ W b)
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingAgreementBelowWith W ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_shallow_weighted_tripling ?_ n hn
  intro b hb hb9 _ _
  refine triplingAgreement_of_deepAdaptiveComplementWith hW
    (fun z => (deepAdaptiveTriplingWeight_le_shallowAdaptive z).trans (hge z)) hp ?_ hb hb9
  intro a ha ha9 hcovered hfree he h26 hterminal hr hsecond hdeep hmerge hbelow
  by_cases hsec : TriplingShallowSecondaryFree a
  · exact triplingAgreement_of_shallowSecondaryFree hp hsec
  by_cases hlong : TriplingShallowSecondaryLong a
  · obtain ⟨k, h, u, rfl, hshape, hu⟩ := hlong
    exact (triplingComparison_iff_shallowSecondary hp hu.pos hshape).mpr
      (triplingAgreement_of_shallowLongReturn hp hW
        hshape hu ((shallowAdaptive_price (by omega)).trans (hge _)) hbelow)
  by_cases hband : a % 4608 = 505
  · exact triplingAgreement_of_shallowEvenBandOfMod4608 hW hp
      hband ((shallowAdaptive_price (by omega)).trans (hge _)) hbelow
  exact hs a ha ha9 (by
    simp [TriplingShallowAdaptiveCovered, hcovered, hfree, he, h26, hterminal, hr,
      hsecond, hdeep, hmerge, hsec, hlong, hband]) hbelow

/-- Descent on the remaining shallow adaptive complement implies Collatz convergence. -/
theorem collatz_of_shallowAdaptiveTriplingComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n :=
  collatz_of_shallowAdaptiveTriplingComplementWith shallowAdaptiveTriplingWeight_compatible
    (fun _ => le_rfl) hs n hn

#print axioms shallowAdaptiveTriplingWeight_compatible
#print axioms deepAdaptiveTriplingWeight_le_shallowAdaptive
#print axioms collatz_of_shallowAdaptiveTriplingComplementWith
#print axioms collatz_of_shallowAdaptiveTriplingComplement

end CollatzConjecture
