import Mathlib.Data.Nat.Basic

namespace CollatzConjecture.Row314FloorReturnContraction

set_option maxRecDepth 20000
set_option exponentiation.threshold 3000

/-- Subtracting the positive affine offset's integer upper bound yields
a coefficientwise dyadic contraction. -/
theorem step {x y : Nat} (eq : 16777216 * y = 59049 * x + 3120382) :
    256 * (y - 1) ≤ x - 1 := by
  omega

theorem steps {x : Nat → Nat}
    (eq : ∀ j, 16777216 * x (j + 1) = 59049 * x j + 3120382)
    (k : Nat) : 256^k * (x k - 1) ≤ x 0 - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (step (eq k))) ih

/-- The rank comparison follows from 101 returns, a positive source fee,
and a terminal fee bounded by the stock Independent price ceiling. -/
theorem affordable {B C sourceFee terminalFee : Nat}
    (returnBound : 256^101 * (C - 1) ≤ B - 1)
    (large : 2^808 ≤ B) (positive : 0 < sourceFee)
    (bounded : terminalFee ≤ 2^807) :
    terminalFee * C < sourceFee * B := by
  have bound : (2 * 2^807) * (C - 1) ≤ B - 1 := by
    rw [show (2 : Nat) * 2^807 = 256^101 by decide +kernel]
    exact returnBound
  have cap : 2^807 * C < B := by
    have doubled : 2 * (2^807 * C) < 2 * B := by
      have addBack : C ≤ (C - 1) + 1 := by omega
      calc
        2 * (2^807 * C) = (2 * 2^807) * C := (Nat.mul_assoc _ _ _).symm
        _ ≤ (2 * 2^807) * ((C - 1) + 1) := Nat.mul_le_mul_left _ addBack
        _ = (2 * 2^807) * (C - 1) + 2^808 := by
          rw [Nat.mul_add, Nat.mul_one,
            show (2 : Nat) * 2^807 = 2^808 by decide +kernel]
        _ ≤ (B - 1) + 2^808 := Nat.add_le_add_right bound _
        _ < 2 * B := by omega
    omega
  calc
    terminalFee * C ≤ 2^807 * C := Nat.mul_le_mul_right _ bounded
    _ < B := cap
    _ ≤ sourceFee * B := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right B positive

end CollatzConjecture.Row314FloorReturnContraction
