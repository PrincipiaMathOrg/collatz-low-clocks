import Collatz.Community.Ledger.TriplingWidthOnePhaseOneTail
import Collatz.Community.Ledger.TriplingWidthOneSecondaryEight

namespace CollatzConjecture.TriplingSecondaryTailDispatch

/-- Both phase-four, upper-clock-three tails, in the parameters used by the route. -/
def Covered (b : ℕ) : Prop :=
  ∃ d u v, TriplingFiniteUpperParameters b d u 3 v ∧
    triplingFiniteUpperPhase d u = 4 ∧ 512 ∣ 3*v+1

theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {b : ℕ} (hb9 : b%9=1)
    (h : Covered b) (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  obtain ⟨d,u,v,par,phase,secondary⟩ := h
  have hd : d=1 ∨ d=2 := by
    unfold triplingFiniteUpperPhase at phase
    split_ifs at phase <;> omega
  have upper : 81*u=1+8*v := by
    have h := par.upper
    rw [phase] at h
    norm_num at h
    exact h
  obtain ⟨w,he⟩ := secondary
  rcases hd with rfl | rfl
  · have eb : b=2*u := by simpa using par.base
    subst b
    exact TriplingWidthOnePhaseOneTail.agreement hp hw par.odd_v hb9 upper he below
  · have eb : b=4*u := by simpa using par.base
    subst b
    exact TriplingWidthOneSecondaryEight.agreement hp hw par.odd_v upper he below

/-- The original induction needs only the complement of these two complete tails. -/
theorem collatz_of_remaining
    (remaining : ∀ b : ℕ, 0 < b → b%9=1 → ¬TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b → ¬Covered b →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (hn : 0<n) : ReachesOne n := by
  apply collatz_of_jointReturnComplement ?_ n hn
  intro b hb hb9 hcov hrem hbelow
  by_cases h : Covered b
  · apply agreement (P:=ReachesOne) _ shallowAdaptiveTriplingWeight_compatible hb9 h hbelow
    intro x
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  · exact remaining b hb hb9 hcov hrem h hbelow

#print axioms agreement
#print axioms collatz_of_remaining
end CollatzConjecture.TriplingSecondaryTailDispatch
