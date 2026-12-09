import Collatz.Ledger.OddRunUnits
import Collatz.Ledger.OddMergerObstruction

/-! # Comparing the shifted terms of two visitors with independent clocks -/

namespace CollatzConjecture

open Function

/-- Clearing the clocks at a common state reverses the order of the
    homogeneous terms in the corresponding correction terms. -/
theorem shortcut_commonHit_scaledCorrection_le_of_homogeneous_le {x y i j : ℕ}
    (hhit : shortcutStep^[i] x = shortcutStep^[j] y)
    (hle : 2 ^ j * (shortcutSlope i x * (x + 1)) ≤
      2 ^ i * (shortcutSlope j y * (y + 1))) :
    2 ^ i * shortcutShiftedCorrection j y ≤ 2 ^ j * shortcutShiftedCorrection i x := by
  have hsum : 2 ^ j * (shortcutSlope i x * (x + 1) + shortcutShiftedCorrection i x) =
      2 ^ i * (shortcutSlope j y * (y + 1) + shortcutShiftedCorrection j y) := by
    rw [← shortcutShifted_affine i x, ← shortcutShifted_affine j y, hhit]
    ac_rfl
  rw [Nat.mul_add (2 ^ j) (shortcutSlope i x * (x + 1)) (shortcutShiftedCorrection i x),
    Nat.mul_add (2 ^ i) (shortcutSlope j y * (y + 1)) (shortcutShiftedCorrection j y)] at hsum
  omega

/-- A visit starting even with the larger aligned homogeneous term inherits
    any relative correction budget of the other visit. Its first even step
    bounds how small its starting height can be. -/
theorem shortcut_evenVisitor_shiftedHeight_of_homogeneous_le {x y i j P Q : ℕ}
    (hhit : shortcutStep^[i] x = shortcutStep^[j] y) (he : Even y) (hj : 0 < j)
    (hle : 2 ^ j * (shortcutSlope i x * (x + 1)) ≤
      2 ^ i * (shortcutSlope j y * (y + 1)))
    (hbudget : Q * shortcutShiftedCorrection i x ≤ P * (shortcutSlope i x * (x + 1))) :
    Q ≤ P * (y + 1) := by
  let A := shortcutSlope i x * (x + 1)
  let B := shortcutSlope j y * (y + 1)
  have horder := shortcut_commonHit_scaledCorrection_le_of_homogeneous_le hhit hle
  have hscaled : 2 ^ i * (Q * shortcutShiftedCorrection j y) ≤ 2 ^ i * (P * B) := by
    calc
      _ = Q * (2 ^ i * shortcutShiftedCorrection j y) := by ring
      _ ≤ Q * (2 ^ j * shortcutShiftedCorrection i x) := Nat.mul_le_mul_left Q horder
      _ = 2 ^ j * (Q * shortcutShiftedCorrection i x) := by ring
      _ ≤ 2 ^ j * (P * A) := Nat.mul_le_mul_left _ hbudget
      _ = P * (2 ^ j * A) := by ring
      _ ≤ P * (2 ^ i * B) := Nat.mul_le_mul_left P hle
      _ = _ := by ring
  have hvisitor := Nat.le_of_mul_le_mul_left hscaled (by positivity : 0 < (2 : ℕ) ^ i)
  have hfirst : shortcutSlope j y ≤ shortcutShiftedCorrection j y := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [shortcutSlope, shortcutShiftedCorrection, ite_eq_left he, ite_eq_left he, one_mul]
    omega
  have hmul := (Nat.mul_le_mul_left Q hfirst).trans hvisitor
  have hfact : shortcutSlope j y * Q ≤ shortcutSlope j y * (P * (y + 1)) := by
    simpa only [B, mul_assoc, mul_comm, mul_left_comm] using hmul
  have hs : 0 < shortcutSlope j y := by rw [shortcutSlope_eq_three_pow]; positivity
  exact Nat.le_of_mul_le_mul_left hfact hs

/-- With independent cofactor and time choices, a small visitor still has
    to place its aligned homogeneous term strictly below the older one. -/
theorem shortcut_smallEvenVisitor_homogeneous_lt {x y i j P Q : ℕ}
    (hhit : shortcutStep^[i] x = shortcutStep^[j] y) (he : Even y) (hj : 0 < j)
    (hbudget : Q * shortcutShiftedCorrection i x ≤ P * (shortcutSlope i x * (x + 1)))
    (hsmall : P * (y + 1) < Q) :
    2 ^ i * (shortcutSlope j y * (y + 1)) < 2 ^ j * (shortcutSlope i x * (x + 1)) := by
  apply lt_of_not_ge
  intro hle
  exact (not_lt_of_ge (shortcut_evenVisitor_shiftedHeight_of_homogeneous_le hhit he hj hle hbudget)) hsmall

#print axioms shortcut_commonHit_scaledCorrection_le_of_homogeneous_le
#print axioms shortcut_evenVisitor_shiftedHeight_of_homogeneous_le
#print axioms shortcut_smallEvenVisitor_homogeneous_lt

end CollatzConjecture
