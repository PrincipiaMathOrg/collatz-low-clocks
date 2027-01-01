import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseOrders

/- [lean-i] Orders+Comparisons landed; fix thm1 X<=1.
Q(B) 4-phase e=1 rotations vs ACDE(s-1) (lean-a1ad7c370e95, sharp
hypothesis 2 <= 3*c + X i.e. c >= 2/3 - X/3, Y <= 1/8, U >= 1,
0 <= X <= 1, c < 1). Abstract only; optimality NOT established. -/

namespace SharpFourPhaseOrders

theorem eacd_le_acde_shift1_e1 (X Y U c : ℝ) (hU : 1 ≤ U)
    (hY : Y ≤ 1 / 8) (hY0 : 0 ≤ Y) (hX0 : 0 ≤ X) (hX : X ≤ 1) (hc1 : c < 1)
    (hsharp : 2 ≤ 3 * c + X) :
    aff U (-c) (aff Y c (aff X (-2) (aff (3 / 2) 2 0))) ≤
      acde (X / 2) (2 * Y) (3 * U / 2) (2 * (3 / 2) / 3) c := by
  have hid : acde (X / 2) (2 * Y) (3 * U / 2) (2 * (3 / 2) / 3) c -
        aff U (-c) (aff Y c (aff X (-2) (aff (3 / 2) 2 0))) =
      U * (c + Y * (2 * X - 2 * c - 4)) := by
    rw [acde_shift1_formula, eacd_formula]
    ring
  have hbr : 0 ≤ c + Y * (2 * X - 2 * c - 4) := by
    nlinarith [mul_le_mul_of_nonneg_left hY
      (show (0:ℝ) ≤ 2 * c + 4 - 2 * X by nlinarith)]
  have hprod : 0 ≤ U * (c + Y * (2 * X - 2 * c - 4)) :=
    mul_nonneg (by linarith) hbr
  linarith

theorem deac_le_acde_shift1_e1 (X Y U c : ℝ) (hU : 1 ≤ U)
    (hY : Y ≤ 1 / 8) (hY0 : 0 ≤ Y) (hX0 : 0 ≤ X) (hX : X ≤ 1)
    (hc1 : c < 1) (hsharp : 2 ≤ 3 * c + X) :
    aff Y c (aff X (-2) (aff (3 / 2) 2 (aff U (-c) 0))) ≤
      acde (X / 2) (2 * Y) (3 * U / 2) (2 * (3 / 2) / 3) c := by
  have hid : acde (X / 2) (2 * Y) (3 * U / 2) (2 * (3 / 2) / 3) c -
        aff Y c (aff X (-2) (aff (3 / 2) 2 (aff U (-c) 0))) =
      (2 * X * Y + c - 2 * (c + 2) * Y)
        - 3 * (U - 1) * (X * Y * c - 2 * X * Y + 2 * Y * c + 4 * Y - 2 * c) / 2 := by
    rw [acde_shift1_formula, deac_formula]
    ring
  have h1 : 0 ≤ 2 * X * Y + c - 2 * (c + 2) * Y := by
    nlinarith [mul_le_mul_of_nonneg_left hY
      (show (0:ℝ) ≤ 2 * c + 4 - 2 * X by nlinarith)]
  have hbr : X * Y * c - 2 * X * Y + 2 * Y * c + 4 * Y - 2 * c ≤ 0 := by
    nlinarith [mul_nonneg hY0 hX0,
      mul_le_mul_of_nonneg_left hY (show (0:ℝ) ≤ c + 2 by nlinarith),
      mul_le_mul_of_nonneg_right hX hY0]
  have h2 : 0 ≤ - 3 * (U - 1) *
      (X * Y * c - 2 * X * Y + 2 * Y * c + 4 * Y - 2 * c) / 2 := by
    have h3 : 0 ≤ (U - 1) *
        -(X * Y * c - 2 * X * Y + 2 * Y * c + 4 * Y - 2 * c) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [h3]
  linarith

theorem ecda_le_acde_shift1_e1 (X Y U c : ℝ) (hU : 1 ≤ U)
    (hY : Y ≤ 1 / 8) (hY0 : 0 ≤ Y) (hX : X ≤ 1)
    (hc1 : c < 1) (hsharp : 2 ≤ 3 * c + X) :
    aff X (-2) (aff U (-c) (aff Y c (aff (3 / 2) 2 0))) ≤
      acde (X / 2) (2 * Y) (3 * U / 2) (2 * (3 / 2) / 3) c := by
  have hid : acde (X / 2) (2 * Y) (3 * U / 2) (2 * (3 / 2) / 3) c -
        aff X (-2) (aff U (-c) (aff Y c (aff (3 / 2) 2 0))) =
      U * (c - 2 * Y * c - 2 * Y)
        + (X - 1) * (U * (Y * c + 4 * Y - 2 * c) + c - 2) := by
    rw [acde_shift1_formula, ecda_formula]
    ring
  have hcoeff : U * (Y * c + 4 * Y - 2 * c) + c - 2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hY
      (show (0:ℝ) ≤ U * (c + 4) by nlinarith [mul_nonneg (show (0:ℝ) ≤ U - 1 by linarith) (show (0:ℝ) ≤ c + 4 by linarith)]),
      mul_le_mul_of_nonneg_left hU (show (0:ℝ) ≤ 2 * c - Y * c - 4 * Y by nlinarith)]
  have h1 : 0 ≤ U * (c - 2 * Y * c - 2 * Y) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hY
      (show (0:ℝ) ≤ 2 * c + 2 by nlinarith)]
  have h2 : 0 ≤ (X - 1) * (U * (Y * c + 4 * Y - 2 * c) + c - 2) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hcoeff
  linarith

end SharpFourPhaseOrders
