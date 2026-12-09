import Collatz.Community.Ledger.TriplingWholeClockSeventeen
import Collatz.Community.Ledger.TriplingWholeClockTwentyOne
import Collatz.Ledger.TriplingJointReturnClosure

namespace CollatzConjecture.TriplingWholeClocksSeventeenTwentyOneJointDispatch

/-- The original joint-return guards remain in the induction.
Every finite-upper witness at a residual base now has a clock different from both
17 and 21. -/
theorem collatzOfJointReturnWithWholeClocksSeventeenAndTwentyOneRemoved {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (hge : ∀ b, shallowAdaptiveTriplingWeight b ≤ W b)
    (step : ∀ b, 0 < b → b%9 = 1 → ¬TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b →
      (∀ d u g v, TriplingFiniteUpperParameters b d u g v → g ≠ 17 ∧ g ≠ 21) →
      TriplingAgreementBelowWith W ReachesOne b → (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (hn : 0<n) : ReachesOne n := by
  apply collatz_of_jointReturnComplementWith hw hge ?_ n hn
  intro b positive admitted outside remaining below
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  by_cases atTwentyOne : ∃ d u v, TriplingFiniteUpperParameters b d u 21 v
  · obtain ⟨d,u,v,params⟩ := atTwentyOne
    have phase : triplingFiniteUpperPhase d u = d+2 ∨ triplingFiniteUpperPhase d u = d+3 := by
      unfold triplingFiniteUpperPhase
      split <;> simp
    rw [params.base] at admitted below ⊢
    exact TriplingWholeClockTwentyOne.triplingAgreementEntireUpperClockTwentyOne
      hp hw params.depth_le phase admitted params.odd_v params.upper below
  by_cases atSeventeen : ∃ d u v, TriplingFiniteUpperParameters b d u 17 v
  · obtain ⟨d,u,v,params⟩ := atSeventeen
    exact TriplingWholeClockSeventeen.triplingFiniteUpperAgreementAtEntireClockSeventeen
      hp hw params admitted below
  · apply step b positive admitted outside remaining _ below
    intro d u g v params
    constructor
    · rintro rfl
      exact atSeventeen ⟨d,u,v,params⟩
    · rintro rfl
      exact atTwentyOne ⟨d,u,v,params⟩

#print axioms collatzOfJointReturnWithWholeClocksSeventeenAndTwentyOneRemoved
end CollatzConjecture.TriplingWholeClocksSeventeenTwentyOneJointDispatch
