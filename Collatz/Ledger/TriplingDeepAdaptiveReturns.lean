import Collatz.Ledger.TriplingBlockedPhase
import Collatz.Ledger.TriplingMinusSeventeenSecondReturn
import Collatz.Ledger.TriplingMinusTwentySixTerminal
import Collatz.Ledger.TriplingRationalAttachment

namespace CollatzConjecture

open Function

/-- One residue of the shallow blocked return merges before any paid comparison. -/
theorem triplingAgreement_of_shallowBlockedMerger {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (hb : b % 576 = 217) :
    P b ↔ P (9 * b - 1) := by
  let k := b / 576
  have hbase : 217 + 576 * k = b := by
    rw [← hb]
    exact Nat.mod_add_div b 576
  have hleft : shortcutStep^[6] b = 92 + 243 * k := by
    rw [← hbase, show 576 * k = 2 ^ 6 * (9 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[6] 217 = 92 by decide, show shortcutSlope 6 217 = 27 by decide]
    ring
  have hright : shortcutStep^[6] (9 * b - 1) = 92 + 243 * k := by
    rw [show 9 * b - 1 = 1952 + 2 ^ 6 * (81 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[6] 1952 = 92 by decide, show shortcutSlope 6 1952 = 3 by decide]
    ring
  have hlabel (n x : ℕ) : P x ↔ P (shortcutStep^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  have h₁ : P b ↔ P (92 + 243 * k) := by simpa only [hleft] using hlabel 6 b
  have h₂ : P (9 * b - 1) ↔ P (92 + 243 * k) := by
    simpa only [hright] using hlabel 6 (9 * b - 1)
  exact h₁.trans h₂.symm

/-- Give the deep lower return the full budget in either cofactor phase. -/
noncomputable def deepAdaptiveTriplingWeight (b : ℕ) : ℕ :=
  if 274877906944 ∣ 3 * b + 1 then 1048576 * b else adaptiveTriplingWeight b

theorem deepAdaptiveTriplingWeight_compatible :
    TriplingRaisedWeightCompatible deepAdaptiveTriplingWeight :=
  triplingDeepReturn_weight_compatible adaptiveTriplingWeight_compatible

theorem adaptiveTriplingWeight_le_deepAdaptive (b : ℕ) :
    adaptiveTriplingWeight b ≤ deepAdaptiveTriplingWeight b := by
  unfold deepAdaptiveTriplingWeight
  split_ifs
  · exact adaptiveTriplingWeight_compatible.2.1 b
  · exact le_rfl

/-- The combined descent survives a compatible increase of the deep adaptive weight. -/
theorem triplingAgreement_of_deepAdaptiveComplementWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hcompat : TriplingRaisedWeightCompatible W)
    (hraise : ∀ b, deepAdaptiveTriplingWeight b ≤ W b)
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ ExtendedTriplingCovered b →
      ¬ TriplingFreePhaseBase b → b % 2359296 ≠ 718831 →
      ¬ TriplingAdditionalMinusTwentySixCovered b → ¬ TriplingMinusTwentySixTerminalCovered b →
      ¬ TriplingRationalAttachmentCovered b → ¬ TriplingMinusSeventeenSecondReturn b →
      ¬ (274877906944 ∣ 3 * b + 1) → b % 576 ≠ 217 →
      TriplingAgreementBelowWith W P b → (P b ↔ P (9 * b - 1)))
    {b : ℕ} (hb : 0 < b) (hb9 : b % 9 = 1) : P b ↔ P (9 * b - 1) := by
  refine triplingAgreement_of_adaptiveComplementWith hcompat
    (fun a => (adaptiveTriplingWeight_le_deepAdaptive a).trans (hraise a)) hp ?_ hb hb9
  intro a ha ha9 hcovered hfree he hbelow
  by_cases hdeep : 274877906944 ∣ 3 * a + 1
  · have hprice : 1048576 * a ≤ W a := by
      simpa only [deepAdaptiveTriplingWeight, if_pos hdeep] using hraise a
    exact triplingAgreement_of_deepPositiveReturn hp hcompat ha9 hdeep hprice hbelow
  by_cases h26 : TriplingAdditionalMinusTwentySixCovered a
  · exact triplingAgreement_of_additionalMinusTwentySix hcompat hp h26 hbelow
  by_cases hterminal : TriplingMinusTwentySixTerminalCovered a
  · exact triplingAgreement_of_minusTwentySixTerminal hcompat hp hterminal hbelow
  by_cases hr : TriplingRationalAttachmentCovered a
  · exact triplingAgreement_of_rationalAttachmentCoveredWith hcompat hp hr hbelow
  by_cases hsecond : TriplingMinusSeventeenSecondReturn a
  · exact triplingAgreement_of_minusSeventeenSecondReturn hp hcompat hsecond hbelow
  by_cases hmerge : a % 576 = 217
  · exact triplingAgreement_of_shallowBlockedMerger hp hmerge
  · exact hs a ha ha9 hcovered hfree he h26 hterminal hr hsecond hdeep hmerge hbelow

/-- The deep lower return and earlier adaptive families use a single induction. -/
theorem collatz_of_deepAdaptiveTriplingComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ ExtendedTriplingCovered b →
      ¬ TriplingFreePhaseBase b → b % 2359296 ≠ 718831 →
      ¬ TriplingAdditionalMinusTwentySixCovered b → ¬ TriplingMinusTwentySixTerminalCovered b →
      ¬ TriplingRationalAttachmentCovered b → ¬ TriplingMinusSeventeenSecondReturn b →
      ¬ (274877906944 ∣ 3 * b + 1) → b % 576 ≠ 217 →
      TriplingAgreementBelowWith deepAdaptiveTriplingWeight ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_shallow_weighted_tripling ?_ n hn
  intro b hb hb9 _ _
  exact triplingAgreement_of_deepAdaptiveComplementWith deepAdaptiveTriplingWeight_compatible
    (fun _ => le_rfl) hp hs hb hb9

#print axioms triplingAgreement_of_shallowBlockedMerger
#print axioms deepAdaptiveTriplingWeight_compatible
#print axioms adaptiveTriplingWeight_le_deepAdaptive
#print axioms triplingAgreement_of_deepAdaptiveComplementWith
#print axioms collatz_of_deepAdaptiveTriplingComplement

end CollatzConjecture
