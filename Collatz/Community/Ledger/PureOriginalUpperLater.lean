import Collatz.Community.Ledger.PureSuccessorExactClock

namespace CollatzConjecture.PureOriginalUpperLater
open Function MixedLateSquare TriplingNineStackedThree EvenCoverActualParent

set_option exponentiation.threshold 430000
set_option maxRecDepth 190000
set_option maxHeartbeats 24000000

def Pays (t clock : ℕ) : Prop :=
  let y := shortcutStep^[exponent t+clock] (9*source t-1)
  0 < y ∧ cost*y ≤ W (source t)

def check (t clock : ℕ) : Bool :=
  let y := PureSuccessorExactClock.endpoint clock (PureExitSandwich.U (grade t))
  decide (0 < y ∧ cost*y ≤ 81000*source t)

/-- A positive post-exit replay is a receipt at the full original cost. -/
theorem certify (t clock : ℕ) (checked : check t clock = true) : Pays t clock := by
  have price : W (source t) = 81000*source t := by
    rw [PureCurrentIndices.shape t]
    exact HeightThreeNormalForm.price (PureCurrentIndices.centre t)
  have exit := (MixedLateMargins.exit (grade t)).2
  change shortcutStep^[exponent t] (9*source t-1) = PureExitSandwich.U (grade t) at exit
  unfold check at checked
  obtain ⟨positive, cash⟩ := of_decide_eq_true checked
  rw [PureSuccessorExactClock.endpoint_eq] at positive cash
  unfold Pays
  rw [Nat.add_comm (exponent t) clock, iterate_add_apply, exit, price]
  exact ⟨positive, cash⟩

theorem grade0 : Pays 0 490 := certify 0 490 (by decide +kernel)

theorem grade192 : Pays 192 1067 := certify 192 1067 (by decide +kernel)

theorem grade4096 : Pays 4096 11539 := certify 4096 11539 (by decide +kernel)

#print axioms certify
#print axioms grade0
#print axioms grade192
#print axioms grade4096
end CollatzConjecture.PureOriginalUpperLater
