import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseOrders
import Collatz.Community.Ledger.SharpFourPhaseComparisons

/- [lean-i] BACKUP do-not-submit until SharpFourPhaseComparisons landed.
Q(B) 4-phase CDEA slope case at sharp c (lean-a1ad7c370e95):
Diff2(0) >= 0 for e=2 (V=9/4, Y<=1/16, c>=1/2) and e>=3
(V>=27/8, Y<=1/32, V*Y<=27/256, c>=7/12), weakening the
c>=2/3 hypothesis in diff2_zero_nonneg_e3 to the sharp range.
Combined with cdea_le_acde_shift2 when B1 <= 0.
Abstract only; optimality/Q(B)/Collatz NOT established. -/

namespace SharpFourPhaseOrders

theorem diff2_zero_nonneg_e2 (Y U c : ℝ) (hU : 1 ≤ U)
    (hY : Y ≤ 1 / 16) (hY0 : 0 ≤ Y) (hc : 1 / 2 ≤ c) (hc1 : c < 1) :
    0 ≤ U * (9 / 4) * (2 * c - 4 * (c + 2) * Y)
      - (4 / 9) * (c + 2) * (9 / 4) + 4 := by
  have hbr : 0 ≤ (9 / 4 : ℝ) * (2 * c - 4 * (c + 2) * Y) := by
    nlinarith [mul_le_mul_of_nonneg_left hY
      (show (0:ℝ) ≤ 4 * (c + 2) by linarith)]
  have h := mul_le_mul_of_nonneg_left hU hbr
  nlinarith [h]

theorem diff2_zero_nonneg_e3_sharp (Y U V c : ℝ) (hU : 1 ≤ U)
    (hV : 27 / 8 ≤ V) (hY : Y ≤ 1 / 32) (hVY : V * Y ≤ 27 / 256)
    (hY0 : 0 ≤ Y) (hc : 7 / 12 ≤ c) (hc1 : c < 1) :
    0 ≤ U * V * (2 * c - 4 * (c + 2) * Y)
      - (4 / 9) * (c + 2) * V + 4 := by
  have hbr : 0 ≤ V * (2 * c - 4 * (c + 2) * Y) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ V by linarith) hY0,
      mul_le_mul_of_nonneg_left hY
        (show (0:ℝ) ≤ 4 * (c + 2) by linarith)]
  have hU' := mul_le_mul_of_nonneg_left hU hbr
  have hVY' : 4 * (c + 2) * (V * Y) ≤ 4 * 3 * (27 / 256) := by
    nlinarith [mul_le_mul_of_nonneg_left hVY
      (show (0:ℝ) ≤ 4 * (c + 2) by linarith),
      mul_nonneg (show (0:ℝ) ≤ V by linarith) hY0]
  nlinarith [hU', hVY']

theorem cdea_le_acde_shift2_e2 (X Y U c : ℝ) (hX : 0 ≤ X)
    (hU : 1 ≤ U) (hY : Y ≤ 1 / 16) (hY0 : 0 ≤ Y)
    (hc : 1 / 2 ≤ c) (hc1 : c < 1)
    (hB : U * (9 / 4) * (2 * c - (c + 2) * Y) - (c + 2) * (9 / 4) + 4 ≤ 0) :
    aff X (-2) (aff (9 / 4) 2 (aff U (-c) (aff Y c 0))) ≤
      acde (X / 4) (4 * Y) (9 * U / 4) (4 * (9 / 4) / 9) c :=
  cdea_le_acde_shift2 X Y U (9 / 4) c hX hB
    (diff2_zero_nonneg_e2 Y U c hU hY hY0 hc hc1)

theorem cdea_le_acde_shift2_e3_sharp (X Y U V c : ℝ) (hX : 0 ≤ X)
    (hU : 1 ≤ U) (hV : 27 / 8 ≤ V) (hY : Y ≤ 1 / 32)
    (hVY : V * Y ≤ 27 / 256) (hY0 : 0 ≤ Y)
    (hc : 7 / 12 ≤ c) (hc1 : c < 1)
    (hB : U * V * (2 * c - (c + 2) * Y) - (c + 2) * V + 4 ≤ 0) :
    aff X (-2) (aff V 2 (aff U (-c) (aff Y c 0))) ≤
      acde (X / 4) (4 * Y) (9 * U / 4) (4 * V / 9) c :=
  cdea_le_acde_shift2 X Y U V c hX hB
    (diff2_zero_nonneg_e3_sharp Y U V c hU hV hY hVY hY0 hc hc1)

end SharpFourPhaseOrders
