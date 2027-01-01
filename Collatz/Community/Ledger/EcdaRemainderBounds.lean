import Mathlib

/- ECDA remainder abstract bounds (lean-9e47f97d88b8, stage after
EcdaAffineReduction landed 2b56592e). Abstract exact arithmetic only,
from n-9fc4bca807 (d<a case, c in [0,2/3]) and n-48dfd4bad1
(c>=2/3 same-s case). With A = c+2, X = 2^-a, Y = 2^-g,
U = (3/2)^d, the paper diffs are
  E1  = EACD - ECDA = (1-X)(2-c+U(2c-YA)),
  D_E = DEAC - ECDA >= A(1-Y) - X(2-c) - XU(2c+Y(2-c))
(the dropped term XY[AV(U-1)+4] >= 0 is NOT formalized here).
This file proves: E1 >= 0 when UY <= 1/2 and c <= 2/3; E1 >= 0 when
c >= 2/3 and Y <= 1/2; and the three d<a lower bounds for the D_E
right-hand side (Y <= 1/4 with X,XU <= 1/2; Y = 1/2 with X <= 1/16,
XU <= 27/128; Y = 1/2 with X <= 1/16, XU <= 9/64).
NOT established: identification of E1/D_E with order values, the
remaining d<a finite box (s+delta=1, d<=2, a<=3), the a<=d assembly,
ECDA elimination, Q(B), persistence. Corrected (1,1) mU form only;
no form using 3c-X(7c-1)/4 appears here. -/

namespace EcdaRemainderBounds

theorem e1_nonneg_of_UY_le_half (c X Y U : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 3)
    (hX1 : X ≤ 1) (hU : 0 ≤ U) (hUY : U * Y ≤ 1 / 2) :
    0 ≤ (1 - X) * (2 - c + U * (2 * c - Y * (c + 2))) := by
  have hkey : 0 ≤ 2 - c + U * (2 * c - Y * (c + 2)) := by
    nlinarith [mul_le_mul_of_nonneg_right hUY
        (by linarith : (0 : ℝ) ≤ c + 2),
      mul_nonneg hU hc0]
  exact mul_nonneg (by linarith) hkey

theorem e1_nonneg_of_c_ge_two_thirds (c X Y U : ℝ)
    (hc0 : 2 / 3 ≤ c) (hc1 : c ≤ 2)
    (hX1 : X ≤ 1) (hU : 0 ≤ U) (hY : Y ≤ 1 / 2) :
    0 ≤ (1 - X) * (U * (2 * c - Y * (c + 2)) + 2 - c) := by
  have hYA : Y * (c + 2) ≤ (c + 2) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hY
      (by linarith : (0 : ℝ) ≤ c + 2)]
  have hpos : 0 ≤ 2 * c - Y * (c + 2) := by linarith
  have hkey : 0 ≤ U * (2 * c - Y * (c + 2)) + 2 - c := by
    nlinarith [mul_nonneg hU hpos]
  exact mul_nonneg (by linarith) hkey

theorem de_lower_Y_le_quarter (c X Y XU : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 3)
    (hX : X ≤ 1 / 2) (hY : Y ≤ 1 / 4)
    (hXU0 : 0 ≤ XU) (hXU : XU ≤ 1 / 2) :
    1 / 4 + 3 * c / 8
      ≤ (c + 2) * (1 - Y) - X * (2 - c)
        - XU * (2 * c + Y * (2 - c)) := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c + 2)
      (by linarith : (0 : ℝ) ≤ 1 / 4 - Y),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - X)
      (by linarith : (0 : ℝ) ≤ 2 - c),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - XU)
      (by linarith : (0 : ℝ) ≤ 2 * c + (2 - c) / 4),
    mul_nonneg hXU0 (mul_nonneg
      (by linarith : (0 : ℝ) ≤ 1 / 4 - Y)
      (by linarith : (0 : ℝ) ≤ 2 - c))]

theorem de_lower_Y_half_d_ge_three (c X XU : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 3)
    (hX : X ≤ 1 / 16) (hXU : XU ≤ 27 / 128) :
    85 / 128
      ≤ (c + 2) * (1 - 1 / 2) - X * (2 - c)
        - XU * (2 * c + (1 / 2) * (2 - c)) := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 16 - X)
      (by linarith : (0 : ℝ) ≤ 2 - c),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 27 / 128 - XU)
      (by linarith : (0 : ℝ) ≤ 2 * c + (1 / 2) * (2 - c))]

theorem de_lower_Y_half_a_ge_four (c X XU : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 3)
    (hX : X ≤ 1 / 16) (hXU : XU ≤ 9 / 64) :
    47 / 64
      ≤ (c + 2) * (1 - 1 / 2) - X * (2 - c)
        - XU * (2 * c + (1 / 2) * (2 - c)) := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 16 - X)
      (by linarith : (0 : ℝ) ≤ 2 - c),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 9 / 64 - XU)
      (by linarith : (0 : ℝ) ≤ 2 * c + (1 / 2) * (2 - c))]

end EcdaRemainderBounds
