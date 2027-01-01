import Mathlib

/- ECDA d<a finite box (lean-9e47f97d88b8 stage, n-9fc4bca807).
Abstract exact arithmetic only. Remaining d<a box: s+delta=1 so
Y = 1/2, d <= 2, a <= 3, a > d, X = 2^-a, U = (3/2)^d, V = (3/2)^s
with s in {0,1} hence V >= 1, c in [0,2/3], A = c+2. Paper diff
  D_E = DEAC - ECDA
      = A(1-Y) - X(2-c) - 2cXU + XY[AV(U-1) - (2-c)U + 4].
Each theorem below is one (a,d) tuple with concrete X,U and abstract
V >= 1, proving 1/2 <= D_E (exact affine endpoints: D_E >= 1/2 at
c=0 and c=2/3 in every tuple, worst tuple a=1,d=0; mirror
audit/verify_lean_a_9e47_box.py). Hence max(E1,D_E) >= 1/2 > 0 on the
box, without needing E1. NOT established: identification of D_E with
DEAC-ECDA order values, a<=d assembly, ECDA elimination, Q(B). -/

namespace EcdaFiniteBox

theorem de_box_a1_d0 (c V : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 3) (hV : 1 ≤ V) :
    1 / 2 ≤ (c + 2) * (1 - 1 / 2) - (1/2) * (2 - c)
      - 2 * c * (1/2) * (1)
      + (1/2) * (1 / 2) * ((c + 2) * V * ((1) - 1)
        - (2 - c) * (1) + 4) := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ V - 1)
    (by linarith : (0 : ℝ) ≤ c + 2)]

theorem de_box_a2_d0 (c V : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 3) (hV : 1 ≤ V) :
    1 / 2 ≤ (c + 2) * (1 - 1 / 2) - (1/4) * (2 - c)
      - 2 * c * (1/4) * (1)
      + (1/4) * (1 / 2) * ((c + 2) * V * ((1) - 1)
        - (2 - c) * (1) + 4) := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ V - 1)
    (by linarith : (0 : ℝ) ≤ c + 2)]

theorem de_box_a3_d0 (c V : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 3) (hV : 1 ≤ V) :
    1 / 2 ≤ (c + 2) * (1 - 1 / 2) - (1/8) * (2 - c)
      - 2 * c * (1/8) * (1)
      + (1/8) * (1 / 2) * ((c + 2) * V * ((1) - 1)
        - (2 - c) * (1) + 4) := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ V - 1)
    (by linarith : (0 : ℝ) ≤ c + 2)]

theorem de_box_a2_d1 (c V : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 3) (hV : 1 ≤ V) :
    1 / 2 ≤ (c + 2) * (1 - 1 / 2) - (1/4) * (2 - c)
      - 2 * c * (1/4) * (3/2)
      + (1/4) * (1 / 2) * ((c + 2) * V * ((3/2) - 1)
        - (2 - c) * (3/2) + 4) := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ V - 1)
    (by linarith : (0 : ℝ) ≤ c + 2)]

theorem de_box_a3_d1 (c V : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 3) (hV : 1 ≤ V) :
    1 / 2 ≤ (c + 2) * (1 - 1 / 2) - (1/8) * (2 - c)
      - 2 * c * (1/8) * (3/2)
      + (1/8) * (1 / 2) * ((c + 2) * V * ((3/2) - 1)
        - (2 - c) * (3/2) + 4) := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ V - 1)
    (by linarith : (0 : ℝ) ≤ c + 2)]

theorem de_box_a3_d2 (c V : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 3) (hV : 1 ≤ V) :
    1 / 2 ≤ (c + 2) * (1 - 1 / 2) - (1/8) * (2 - c)
      - 2 * c * (1/8) * (9/4)
      + (1/8) * (1 / 2) * ((c + 2) * V * ((9/4) - 1)
        - (2 - c) * (9/4) + 4) := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ V - 1)
    (by linarith : (0 : ℝ) ≤ c + 2)]

end EcdaFiniteBox
