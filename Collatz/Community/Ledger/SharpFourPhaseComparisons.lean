import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseOrders

/- [lean-i] BACKUP do-not-submit until SharpFourPhaseOrders landed.
Q(B) 4-phase comparisons (lean-a1ad7c370e95): CDEA vs ACDE via B1
(e=0,1,2), CDEA vs ACDE(s-2) slope case, e=0 rotations DEAC/EACD/ECDA.
Abstract only; optimality/Q(B)/Collatz NOT established. -/

namespace SharpFourPhaseOrders

theorem cdea_le_acde_of_B1_nonneg (X Y U V c : ℝ) (hX : X ≤ 1)
    (hB : 0 ≤ U * V * (2 * c - (c + 2) * Y) - (c + 2) * V + 4) :
    aff X (-2) (aff V 2 (aff U (-c) (aff Y c 0))) ≤ acde X Y U V c := by
  have h := acde_sub_cdea X Y U V c
  have hprod : 0 ≤ (1 - X) *
      (U * V * (2 * c - (c + 2) * Y) - (c + 2) * V + 4) :=
    mul_nonneg (by linarith) hB
  linarith

theorem B1_nonneg_e0 (Y U c : ℝ) (hU : 1 ≤ U) (hY : Y ≤ 1 / 4)
    (hY0 : 0 ≤ Y) (hc : 2 / 3 ≤ c) :
    0 ≤ U * 1 * (2 * c - (c + 2) * Y) - (c + 2) * 1 + 4 := by
  have hpos : 0 ≤ 2 * c - (c + 2) * Y := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hU hpos]

theorem B1_nonneg_e1 (Y U c : ℝ) (hU : 1 ≤ U) (hY : Y ≤ 1 / 8)
    (hY0 : 0 ≤ Y) (hc : 2 / 3 ≤ c) :
    0 ≤ U * (3 / 2) * (2 * c - (c + 2) * Y) - (c + 2) * (3 / 2) + 4 := by
  have hpos : 0 ≤ 2 * c - (c + 2) * Y := by nlinarith
  have h := mul_le_mul_of_nonneg_right hU hpos
  nlinarith

theorem B1_nonneg_e2 (Y U c : ℝ) (hU : 1 ≤ U) (hY : Y ≤ 1 / 16)
    (hY0 : 0 ≤ Y) (hc : 2 / 3 ≤ c) :
    0 ≤ U * (9 / 4) * (2 * c - (c + 2) * Y) - (c + 2) * (9 / 4) + 4 := by
  have hpos : 0 ≤ 2 * c - (c + 2) * Y := by nlinarith
  have h := mul_le_mul_of_nonneg_right hU hpos
  nlinarith

theorem cdea_le_acde_shift2 (X Y U V c : ℝ) (hX : 0 ≤ X)
    (hB : U * V * (2 * c - (c + 2) * Y) - (c + 2) * V + 4 ≤ 0)
    (hD : 0 ≤ U * V * (2 * c - 4 * (c + 2) * Y)
      - (4 / 9) * (c + 2) * V + 4) :
    aff X (-2) (aff V 2 (aff U (-c) (aff Y c 0))) ≤
      acde (X / 4) (4 * Y) (9 * U / 4) (4 * V / 9) c := by
  have h := acde_shift2_sub_cdea X Y U V c
  have hprod : 0 ≤ -(U * V * (2 * c - (c + 2) * Y) - (c + 2) * V + 4) * X :=
    mul_nonneg (by linarith) hX
  linarith

theorem diff2_zero_nonneg_e3 (Y U V c : ℝ) (hU : 1 ≤ U)
    (hV : 27 / 8 ≤ V) (hVY : V * Y ≤ 27 / 256) (hY0 : 0 ≤ Y)
    (hc : 2 / 3 ≤ c) (hc1 : c < 1) :
    0 ≤ U * V * (2 * c - 4 * (c + 2) * Y)
      - (4 / 9) * (c + 2) * V + 4 := by
  have hbr : 0 ≤ V * (2 * c - 4 * (c + 2) * Y) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ V by linarith) hY0]
  have h := mul_le_mul_of_nonneg_left hU hbr
  nlinarith [h, mul_le_mul_of_nonneg_left hVY
    (show (0:ℝ) ≤ 4 * (c + 2) by linarith)]

theorem eacd_eq_acde_e0 (X Y U c : ℝ) :
    aff U (-c) (aff Y c (aff X (-2) (aff 1 2 0))) =
      acde X Y U 1 c := by
  rw [eacd_formula, acde_formula]
  ring

theorem deac_le_acde_e0 (X Y U c : ℝ) (hU : 1 ≤ U)
    (hY : Y ≤ 1 / 4) (hY0 : 0 ≤ Y) (hX0 : 0 ≤ X) (hX : X ≤ 1)
    (hc : 2 / 3 ≤ c) (hc1 : c < 1) :
    aff Y c (aff X (-2) (aff 1 2 (aff U (-c) 0))) ≤
      acde X Y U 1 c := by
  have hid : acde X Y U 1 c -
        aff Y c (aff X (-2) (aff 1 2 (aff U (-c) 0))) =
      -(U - 1) * (X * Y * c - 2 * X * Y + Y * c + 2 * Y - 2 * c) := by
    rw [acde_formula, deac_formula]
    ring
  have hbr : X * Y * c - 2 * X * Y + Y * c + 2 * Y - 2 * c ≤ 0 := by
    nlinarith [mul_nonneg hY0 hX0, mul_le_mul_of_nonneg_left hY
      (show (0:ℝ) ≤ c + 2 by linarith)]
  have hprod : 0 ≤ -(U - 1) *
      (X * Y * c - 2 * X * Y + Y * c + 2 * Y - 2 * c) := by
    have h2 : 0 ≤ (U - 1) *
        -(X * Y * c - 2 * X * Y + Y * c + 2 * Y - 2 * c) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [h2]
  linarith

theorem ecda_le_acde_e0 (X Y U c : ℝ) (hU : 1 ≤ U)
    (hY : Y ≤ 1 / 4) (hY0 : 0 ≤ Y) (hX : X ≤ 1)
    (hc : 2 / 3 ≤ c) (hc1 : c < 1) :
    aff X (-2) (aff U (-c) (aff Y c (aff 1 2 0))) ≤
      acde X Y U 1 c := by
  have hid : acde X Y U 1 c -
        aff X (-2) (aff U (-c) (aff Y c (aff 1 2 0))) =
      (X - 1) * (U * Y * c + 2 * U * Y - 2 * U * c + c - 2) := by
    rw [acde_formula, ecda_formula]
    ring
  have hbr : U * Y * c + 2 * U * Y - 2 * U * c + c - 2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hY
      (show (0:ℝ) ≤ U * (c + 2) by positivity)]
  have hprod : 0 ≤ (X - 1) *
      (U * Y * c + 2 * U * Y - 2 * U * c + c - 2) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hbr
  linarith

end SharpFourPhaseOrders
