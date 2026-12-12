import Collatz.Community.Ledger.Row314OwnOneCallerFeeJoin0
import Collatz.Community.Ledger.Row314OwnOneCallerFeeJoin1
import Collatz.Community.Ledger.Row314OwnOneCallerFeeJoin2
import Collatz.Community.Ledger.Row314OwnOneCallerFeeJoin3
import Collatz.Community.Ledger.Row314OwnOneCallerFeeJoin4
import Collatz.Community.Ledger.Row314OwnOneCallerFeeJoin5
import Collatz.Community.Ledger.Row314OwnOneCallerFeeJoin6
import Collatz.Community.Ledger.Row314OwnOneCallerFeeJoin7
import Collatz.Community.Ledger.Row314OwnOneCallerFeeJoin8

namespace CollatzConjecture.Row314OwnOneCallerFee

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (Foot)
open Row314JointOwnOne
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem node3_0 (z : ℕ) : CoveredAt (0+3*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 0+3*z=0+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_0 (z/3) included inv positive live unpriced below
  · have eqn : 0+3*z=3+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_3 (z/3) included inv positive live unpriced below
  · have eqn : 0+3*z=6+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_6 (z/3) included inv positive live unpriced below

theorem node3_1 (z : ℕ) : CoveredAt (1+3*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 1+3*z=1+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_1 (z/3) included inv positive live unpriced below
  · have eqn : 1+3*z=4+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_4 (z/3) included inv positive live unpriced below
  · have eqn : 1+3*z=7+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_7 (z/3) included inv positive live unpriced below

theorem node3_2 (z : ℕ) : CoveredAt (2+3*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 2+3*z=2+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_2 (z/3) included inv positive live unpriced below
  · have eqn : 2+3*z=5+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_5 (z/3) included inv positive live unpriced below
  · have eqn : 2+3*z=8+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_8 (z/3) included inv positive live unpriced below

theorem node1_0 (z : ℕ) : CoveredAt (0+1*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 0+1*z=0+3*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node3_0 (z/3) included inv positive live unpriced below
  · have eqn : 0+1*z=1+3*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node3_1 (z/3) included inv positive live unpriced below
  · have eqn : 0+1*z=2+3*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node3_2 (z/3) included inv positive live unpriced below


theorem paid {fee : ℕ → ℕ} {ceiling : ℕ} (included : Tariff fee)
    {P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (notFoot : CanPay fee (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (82+288*h)) : Q P (82+288*h) := by
  have eqn : 82+288*h=82+576*(h/2) := by omega
  rw [eqn] at live notFoot below ⊢
  have grounded := Row314OwnOneFullGradeTable.positive (h/2)
  simpa only [Nat.zero_add, Nat.one_mul] using
    (node1_0 (h/2) included inv (by simpa using grounded) (by simpa using live)
      (by simpa using notFoot) (by simpa using below))

#print axioms paid

end CollatzConjecture.Row314OwnOneCallerFee
