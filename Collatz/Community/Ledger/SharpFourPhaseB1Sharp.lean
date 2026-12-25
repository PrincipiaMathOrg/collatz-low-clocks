import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseOrders
import Collatz.Community.Ledger.SharpFourPhaseComparisons

/- [lean-i] BACKUP do-not-submit until SharpFourPhaseComparisons landed.
Q(B) 4-phase B1 >= 0 at sharp c for e=1 (V=3/2, Y<=1/8, c>=1/3)
and e=2 (V=9/4, Y<=1/16, c>=1/2), hence CDEA <= ACDE(s) directly
in those cases (lean-a1ad7c370e95). For e>=3 B1 can be negative
and the shift2 slope case (CdeaSharp) is used instead.
Abstract only; optimality/Q(B)/Collatz NOT established. -/

namespace SharpFourPhaseOrders

theorem B1_nonneg_e1_sharp (Y U c : ℝ) (hU : 1 ≤ U) (hY : Y ≤ 1 / 8)
    (hY0 : 0 ≤ Y) (hc : 1 / 3 ≤ c) (hc1 : c < 1) :
    0 ≤ U * (3 / 2) * (2 * c - (c + 2) * Y) - (c + 2) * (3 / 2) + 4 := by
  have hbr : 0 ≤ (3 / 2 : ℝ) * (2 * c - (c + 2) * Y) := by
    nlinarith [mul_le_mul_of_nonneg_left hY
      (show (0:ℝ) ≤ c + 2 by linarith)]
  have h := mul_le_mul_of_nonneg_left hU hbr
  nlinarith [h, mul_le_mul_of_nonneg_left hY
    (show (0:ℝ) ≤ c + 2 by linarith)]

theorem B1_nonneg_e2_sharp (Y U c : ℝ) (hU : 1 ≤ U) (hY : Y ≤ 1 / 16)
    (hY0 : 0 ≤ Y) (hc : 1 / 2 ≤ c) (hc1 : c < 1) :
    0 ≤ U * (9 / 4) * (2 * c - (c + 2) * Y) - (c + 2) * (9 / 4) + 4 := by
  have hbr : 0 ≤ (9 / 4 : ℝ) * (2 * c - (c + 2) * Y) := by
    nlinarith [mul_le_mul_of_nonneg_left hY
      (show (0:ℝ) ≤ c + 2 by linarith)]
  have h := mul_le_mul_of_nonneg_left hU hbr
  nlinarith [h, mul_le_mul_of_nonneg_left hY
    (show (0:ℝ) ≤ c + 2 by linarith)]

theorem cdea_le_acde_e1_sharp (X Y U c : ℝ) (hX : X ≤ 1) (hU : 1 ≤ U)
    (hY : Y ≤ 1 / 8) (hY0 : 0 ≤ Y) (hc : 1 / 3 ≤ c) (hc1 : c < 1) :
    aff X (-2) (aff (3 / 2) 2 (aff U (-c) (aff Y c 0))) ≤
      acde X Y U (3 / 2) c :=
  cdea_le_acde_of_B1_nonneg X Y U (3 / 2) c hX
    (B1_nonneg_e1_sharp Y U c hU hY hY0 hc hc1)

theorem cdea_le_acde_e2_sharp (X Y U c : ℝ) (hX : X ≤ 1) (hU : 1 ≤ U)
    (hY : Y ≤ 1 / 16) (hY0 : 0 ≤ Y) (hc : 1 / 2 ≤ c) (hc1 : c < 1) :
    aff X (-2) (aff (9 / 4) 2 (aff U (-c) (aff Y c 0))) ≤
      acde X Y U (9 / 4) c :=
  cdea_le_acde_of_B1_nonneg X Y U (9 / 4) c hX
    (B1_nonneg_e2_sharp Y U c hU hY hY0 hc hc1)

end SharpFourPhaseOrders
