import Collatz.Ledger.TriplingCofactorPartition
import Collatz.Ledger.TriplingRevisedRank

namespace CollatzConjecture

/-- A cheaper comparison at the same odd cofactor and a bridge between the
upper phases give agreement at the target base. -/
theorem triplingAgreement_of_cofactorBudgetedBridge {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ} {b c d s u : ℕ}
    (hb : b = 2 ^ (d + s) * u) (hc : c = 2 ^ d * u) (hu : 0 < u)
    (hc9 : c % 9 = 1) (hbelow : TriplingAgreementBelowWith W P b)
    (hbudget : W c < W b)
    (hphase : P (3 ^ (d + s + 2) * u - 1) ↔ P (3 ^ (d + 2) * u - 1)) :
    P b ↔ P (9 * b - 1) := by
  have hcpos : 0 < c := by rw [hc]; positivity
  have hhelper := hbelow c hcpos hc9 hbudget
  have hcofactor := (triplingCofactor_normalized hp hc hu).mp hhelper
  exact (triplingCofactor_normalized hp hb hu).mpr (hcofactor.trans hphase.symm)

/-- A drop of at least twenty-one binary indices pays for the comparison
using only the upper weight bound at the helper and the lower bound at the target. -/
theorem triplingCofactor_budget_of_largeDrop {W : ℕ → ℕ} {b c d s u : ℕ}
    (hb : b = 2 ^ (d + s) * u) (hc : c = 2 ^ d * u) (hu : 0 < u) (hs : 21 ≤ s)
    (hcap : W c ≤ 2 ^ 20 * c) (hlower : b ≤ W b) : W c < W b := by
  have hcpos : 0 < c := by rw [hc]; positivity
  have hfactor : b = 2 ^ s * c := calc
    b = (2 : ℕ) ^ (d + s) * u := hb
    _ = (2 ^ d * 2 ^ s) * u := congrArg (· * u) (pow_add 2 d s)
    _ = 2 ^ s * (2 ^ d * u) := (Nat.mul_assoc _ _ _).trans (Nat.mul_left_comm _ _ _)
    _ = 2 ^ s * c := congrArg (2 ^ s * ·) hc.symm
  have hpow : (2 : ℕ) ^ 20 < 2 ^ s := Nat.pow_lt_pow_right (by decide) (by omega)
  exact hcap.trans_lt ((Nat.mul_lt_mul_of_pos_right hpow hcpos).trans_le (hfactor.symm.le.trans hlower))

#print axioms triplingAgreement_of_cofactorBudgetedBridge
#print axioms triplingCofactor_budget_of_largeDrop

end CollatzConjecture
