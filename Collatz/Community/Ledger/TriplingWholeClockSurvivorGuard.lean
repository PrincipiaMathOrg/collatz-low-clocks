import Collatz.Community.Ledger.TriplingWholeClockSeventeen
import Collatz.Community.Ledger.TriplingWholeClockTwentyOne

namespace CollatzConjecture.TriplingWholeClockSurvivorGuard

/-- A pointwise guard for the two complete upper-clock results. -/
def NoSolvedUpperClock (b : ℕ) : Prop :=
  ∀ d u g v, TriplingFiniteUpperParameters b d u g v → g ≠ 17 ∧ g ≠ 21

/-- Only the residual guard must be handled by an open branch proof.
The original weight and original induction hypothesis are retained. -/
theorem agreement_of_guard {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {b : ℕ}
    (admitted : b % 9 = 1) (below : TriplingAgreementBelowWith W P b)
    (remaining : NoSolvedUpperClock b → (P b ↔ P (9*b-1))) :
    P b ↔ P (9*b-1) := by
  classical
  by_cases atTwentyOne : ∃ d u v, TriplingFiniteUpperParameters b d u 21 v
  · obtain ⟨d,u,v,params⟩ := atTwentyOne
    have phase : triplingFiniteUpperPhase d u=d+2 ∨ triplingFiniteUpperPhase d u=d+3 := by
      unfold triplingFiniteUpperPhase
      split <;> simp
    rw [params.base] at admitted below ⊢
    exact TriplingWholeClockTwentyOne.triplingAgreementEntireUpperClockTwentyOne
      hp hw params.depth_le phase admitted params.odd_v params.upper below
  by_cases atSeventeen : ∃ d u v, TriplingFiniteUpperParameters b d u 17 v
  · obtain ⟨d,u,v,params⟩ := atSeventeen
    exact TriplingWholeClockSeventeen.triplingFiniteUpperAgreementAtEntireClockSeventeen
      hp hw params admitted below
  · apply remaining
    intro d u g v params
    constructor
    · rintro rfl
      exact atSeventeen ⟨d,u,v,params⟩
    · rintro rfl
      exact atTwentyOne ⟨d,u,v,params⟩

#print axioms agreement_of_guard
end CollatzConjecture.TriplingWholeClockSurvivorGuard
