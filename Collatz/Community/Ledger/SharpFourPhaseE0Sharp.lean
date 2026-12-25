import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseOrders
import Collatz.Community.Ledger.SharpFourPhaseComparisons

/- [lean-i] BACKUP do-not-submit until queue slot frees.
Q(B) 4-phase e=0 rotations at sharp c>=1/3 (the a>=1 case,
X=(1/2)^a<=1/2, c>=(2/3)(1-X)>=1/3; a=0/X=1 is an equality case
handled in final assembly), weakening c>=2/3 in Comparisons
(lean-a1ad7c370e95). Y<=1/4 (g>=2), U>=1.
Abstract only; optimality/Q(B)/Collatz NOT established. -/

namespace SharpFourPhaseOrders

theorem B1_nonneg_e0_sharp (Y U c : ℝ) (hU : 1 ≤ U) (hY : Y ≤ 1 / 4)
    (hY0 : 0 ≤ Y) (hc : 1 / 3 ≤ c) (hc1 : c < 1) :
    0 ≤ U * 1 * (2 * c - (c + 2) * Y) - (c + 2) * 1 + 4 := by
  have hbr : 0 ≤ 2 * c - (c + 2) * Y := by
    nlinarith [mul_le_mul_of_nonneg_left hY
      (show (0:ℝ) ≤ c + 2 by linarith)]
  have h := mul_le_mul_of_nonneg_left hU hbr
  nlinarith [h, mul_le_mul_of_nonneg_left hY
    (show (0:ℝ) ≤ c + 2 by linarith)]

theorem cdea_le_acde_e0_sharp (X Y U c : ℝ) (hX : X ≤ 1) (hU : 1 ≤ U)
    (hY : Y ≤ 1 / 4) (hY0 : 0 ≤ Y) (hc : 1 / 3 ≤ c) (hc1 : c < 1) :
    aff X (-2) (aff 1 2 (aff U (-c) (aff Y c 0))) ≤ acde X Y U 1 c :=
  cdea_le_acde_of_B1_nonneg X Y U 1 c hX
    (B1_nonneg_e0_sharp Y U c hU hY hY0 hc hc1)

theorem deac_le_acde_e0_sharp (X Y U c : ℝ) (hU : 1 ≤ U)
    (hY : Y ≤ 1 / 4) (hY0 : 0 ≤ Y) (hX0 : 0 ≤ X) (hX : X ≤ 1)
    (hc : 1 / 3 ≤ c) (hc1 : c < 1) :
    aff Y c (aff X (-2) (aff 1 2 (aff U (-c) 0))) ≤ acde X Y U 1 c := by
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

theorem ecda_le_acde_e0_sharp (X Y U c : ℝ) (hU : 1 ≤ U)
    (hY : Y ≤ 1 / 4) (hY0 : 0 ≤ Y) (hX : X ≤ 1)
    (hc : 1 / 3 ≤ c) (hc1 : c < 1) :
    aff X (-2) (aff U (-c) (aff Y c (aff 1 2 0))) ≤ acde X Y U 1 c := by
  have hid : acde X Y U 1 c -
        aff X (-2) (aff U (-c) (aff Y c (aff 1 2 0))) =
      (X - 1) * (U * Y * c + 2 * U * Y - 2 * U * c + c - 2) := by
    rw [acde_formula, ecda_formula]
    ring
  have hcoeff : Y * c + 2 * Y - 2 * c ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hY
      (show (0:ℝ) ≤ c + 2 by linarith)]
  have hbr : U * Y * c + 2 * U * Y - 2 * U * c + c - 2 ≤ 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos
      (show (0:ℝ) ≤ U - 1 by linarith) hcoeff]
  have hprod : 0 ≤ (X - 1) * (U * Y * c + 2 * U * Y - 2 * U * c + c - 2) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hbr
  linarith

end SharpFourPhaseOrders
