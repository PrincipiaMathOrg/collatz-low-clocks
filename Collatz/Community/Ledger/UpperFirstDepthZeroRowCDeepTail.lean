import Collatz.Community.Ledger.UpperFirstDepthZeroComparisons
import Collatz.Community.Ledger.TrivialCycleLadder

/-! # The deep tail of row C inside `upperFirst_depthZero`

`UpperFirstDepthZeroComparisons.branchStep_of_rows` proves `Routes.TriplingDescent.BranchStep 0 0`
from the three row label comparisons A (`b = 4t+1`), B (`b = 4t+3`) and C (`b = 8t+3`), `t` odd.
`TrivialCycleLadder.rowC_secondaryTail` closes the comparison at every base of row C with
`4 ^ 17 ∣ 3t + 1`, for every cofactor, under ranked agreement below the base.

This file folds that closure into the branch frontier: `BranchStep 0 0` now follows from rows A
and B together with row C restricted to the bases where `4 ^ 17` does NOT divide `3t + 1`, a band
of at most seventeen secondary exponents. Nothing here closes rows A or B, and nothing here closes
the short-ladder band of row C; the file only removes the already paid part of row C from the
obligation list. -/

namespace CollatzConjecture.UpperFirstDepthZeroRowCDeepTail

open Function Routes.TriplingDescent

private theorem stepLabel (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- Row C with `3t + 1 = 4 ^ 17 * m`: the row's label comparison holds for every cofactor `m`,
under ranked agreement below the base `8t + 3`. -/
theorem rowC_deep {t m : ℕ} (hm : 3 * t + 1 = 4 ^ 17 * m)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne (8 * t + 3)) :
    ReachesOne (9 * t + 4) ↔ ReachesOne (27 * t + 10) := by
  have e : 3 + 8 * t = 8 * t + 3 := by ring
  have key := TrivialCycleLadder.rowC_secondaryTail stepLabel
    shallowAdaptiveTriplingWeight_compatible (le_refl 17) hm (by rw [e]; exact below)
  rw [e] at key
  exact (UpperFirstDepthZeroComparisons.rowC_label stepLabel t).2.2.2.mp key

/-- `BranchStep 0 0` from rows A and B and the short-ladder band of row C. The row C hypothesis
carries the extra premise `¬ 4 ^ 17 ∣ 3t + 1`; the complementary band is discharged by
`rowC_deep`. -/
theorem branchStep_of_rowsAB_shortC
    (hA : ∀ b t : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b → JointBranch 0 0 b →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
      b = 4 * t + 1 → Odd t → (ReachesOne t ↔ ReachesOne (9 * t + 2)))
    (hB : ∀ b t : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b → JointBranch 0 0 b →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
      b = 4 * t + 3 → Odd t → (ReachesOne (9 * t + 8) ↔ ReachesOne (27 * t + 20)))
    (hC : ∀ b t : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b → JointBranch 0 0 b →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
      b = 8 * t + 3 → Odd t → ¬ (4 ^ 17 ∣ 3 * t + 1) →
      (ReachesOne (9 * t + 4) ↔ ReachesOne (27 * t + 10))) :
    BranchStep 0 0 := by
  refine UpperFirstDepthZeroComparisons.branchStep_of_rows hA hB ?_
  intro b t hb h9 hcov hrem hjb hbelow hbt ht
  by_cases hd : (4 : ℕ) ^ 17 ∣ 3 * t + 1
  · obtain ⟨m, hm⟩ := hd
    exact rowC_deep hm (by rw [← hbt]; exact hbelow)
  · exact hC b t hb h9 hcov hrem hjb hbelow hbt ht hd

#print axioms rowC_deep
#print axioms branchStep_of_rowsAB_shortC

end CollatzConjecture.UpperFirstDepthZeroRowCDeepTail
