import Collatz.Community.Ledger.TriplingWholeClockTwentyOne
import Collatz.Ledger.TriplingJointReturnClosure

namespace CollatzConjecture.TriplingWholeClockTwentyOneJointDispatch

/-- The public finite-upper witness supplies depth, the selected phase and the odd cofactor. -/
theorem triplingFiniteUpperAgreementAtEntireClockTwentyOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {b d u v : ℕ} (params : TriplingFiniteUpperParameters b d u 21 v)
    (admitted : b%9 = 1) (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  have phase : triplingFiniteUpperPhase d u = d+2 ∨ triplingFiniteUpperPhase d u = d+3 := by
    unfold triplingFiniteUpperPhase
    split <;> simp
  rw [params.base] at admitted below ⊢
  exact TriplingWholeClockTwentyOne.triplingAgreementEntireUpperClockTwentyOne
    hp hw params.depth_le phase admitted params.odd_v params.upper below

/-- Keep the full original joint-return complement, removing clock 21 on every
finite-upper witness at that base. -/
theorem collatzOfJointReturnWithEntireUpperClockTwentyOneRemoved {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (hge : ∀ b, shallowAdaptiveTriplingWeight b ≤ W b)
    (step : ∀ b, 0 < b → b%9=1 → ¬TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b →
      (∀ d u g v, TriplingFiniteUpperParameters b d u g v → g≠21) →
      TriplingAgreementBelowWith W ReachesOne b → (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (hn : 0<n) : ReachesOne n := by
  apply collatz_of_jointReturnComplementWith hw hge ?_ n hn
  intro b positive admitted outside remaining below
  by_cases atTwentyOne : ∃ d u v, TriplingFiniteUpperParameters b d u 21 v
  · obtain ⟨d,u,v,params⟩ := atTwentyOne
    have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
      rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
      exact (shortcutReachesOne_step_iff x).symm
    exact triplingFiniteUpperAgreementAtEntireClockTwentyOne hp hw params admitted below
  · apply step b positive admitted outside remaining _ below
    rintro d u g v params rfl
    exact atTwentyOne ⟨d,u,v,params⟩

#print axioms collatzOfJointReturnWithEntireUpperClockTwentyOneRemoved
end CollatzConjecture.TriplingWholeClockTwentyOneJointDispatch
