import Collatz.Community.Ledger.PureSuccessorUpper5632

namespace CollatzConjecture.PureSuccessorLower5632
open TriplingNineStackedThree MixedLateSquare
open PureSuccessorLower5120

set_option exponentiation.threshold 400000
set_option maxRecDepth 200000
set_option maxHeartbeats 24000000

private theorem row5632 : LowerPaid 5632 := of_check 5632 131434 (by decide +kernel)
private theorem row5633 : LowerPaid 5633 := of_check 5633 131408 (by decide +kernel)
private theorem row5634 : LowerPaid 5634 := of_check 5634 131366 (by decide +kernel)
private theorem row5635 : LowerPaid 5635 := of_check 5635 131336 (by decide +kernel)

private theorem rows (i : Fin 4) : LowerPaid (5632 + i.val) := by
  fin_cases i
  · exact row5632
  · exact row5633
  · exact row5634
  · exact row5635

theorem lower (t : ℕ) (lo : 5632 ≤ t) (hi : t < 5636) : LowerPaid t := by
  have h := rows ⟨t - 5632, by omega⟩
  change LowerPaid (5632 + (t - 5632)) at h
  rwa [Nat.add_sub_of_le lo] at h

theorem original (t : ℕ) (lo : 5632 ≤ t) (hi : t < 5636) :
    PureExitCertificates.Certified t :=
  PureUpperRankTransfer.originalBoth (PureSuccessorUpper5632.certificates t lo (by omega))
    (lower t lo hi)

theorem successor (t : ℕ) (lo : 5632 ≤ t) (hi : t < 5636)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t)) :
    P (source t) ↔ P (9 * source t - 1) :=
  bothPay (lower t lo hi) (PureSuccessorUpper5632.certificates t lo (by omega)) inv below

#print axioms lower
#print axioms original
#print axioms successor
end CollatzConjecture.PureSuccessorLower5632
