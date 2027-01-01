import Mathlib

/-!
[lean-c] CdeaDeltaNegOneStage1: stage 1 of lean-2359edef65d1
(Q(B) delta=-1 CDEA elimination, c >= 8/9, paper n-1cff36e0f5).
Abstract closed-form expressions for the block-order values with
X = 2^-a, Y = 2^-g, U = (3/2)^d, V = (3/2)^e (script
audit/verify_thinking_e_qb_delta_neg.py, vals), the trivial
a = 0 / e = 1 equalities, the bound CDEA <= c*W (W = U*V), and the
three analytic partner cases of the paper proof:
r >= 4, k >= 9 via ACDE(t=4); r <= 3, k >= 5 via ACDE(t=3) gap;
k <= 8, a >= 8 via same-s DEAC.  Identification of these
expressions with beta of block orders, and the finite box
k <= 8, a <= 7 (196 tuples), are NOT proved here; they are the
remainder of lean-2359edef65d1.  Abstract only, no ChartAsk claim.
-/

namespace CollatzConjecture.CdeaDeltaNegOneStage1

/-- ACDE order value, counts encoded by X Y U V. -/
def acde (X Y U V c : ℝ) : ℝ :=
  (1 - X) * (-2) * Y * U * V + (1 - Y) * c * U * V
    + (1 - U) * (-c) * V + (1 - V) * 2

/-- CDEA order value. -/
def cdea (X Y U V c : ℝ) : ℝ :=
  (1 - Y) * c * U * V * X + (1 - U) * (-c) * V * X
    + (1 - V) * 2 * X + (1 - X) * (-2)

/-- DEAC order value. -/
def deac (X Y U V c : ℝ) : ℝ :=
  (1 - U) * (-c) * V * X * Y + (1 - V) * 2 * X * Y
    + (1 - X) * (-2) * Y + (1 - Y) * c

/-- Trivial case a = 0 (X = 1): ACDE = CDEA. -/
theorem acde_eq_cdea_of_X_eq_one {Y U V c : ℝ} :
    acde 1 Y U V c = cdea 1 Y U V c := by
  unfold acde cdea
  ring

/-- Trivial case e = 1 (g = 0, Y = 1): DEAC = CDEA. -/
theorem deac_eq_cdea_of_Y_eq_one {X U V c : ℝ} :
    deac X 1 U V c = cdea X 1 U V c := by
  unfold deac cdea
  ring

/-- CDEA closed form (paper n-b20879ab02): with W = U * V,
CDEA = c*W*X*(2-Y) - (c+2)*X*V + 4*X - 2. -/
theorem cdea_eq_closed {X Y U V c : ℝ} :
    cdea X Y U V c
      = c * (U * V) * X * (2 - Y) - (c + 2) * X * V + 4 * X - 2 := by
  unfold cdea
  ring

/-- ACDE(t) closed form: partner counts X' Y' U' V' with U'*V' = W,
ACDE = W*(2c - Y'*((c+2) - 2X')) + 2 - (c+2)*V'. -/
theorem acde_eq_closed {X Y U V c : ℝ} :
    acde X Y U V c
      = (U * V) * (2 * c - Y * ((c + 2) - 2 * X)) + 2 - (c + 2) * V := by
  unfold acde
  ring

/-- Same-s DEAC - CDEA factorization (paper DD). -/
theorem deac_sub_cdea {X Y U V c : ℝ} :
    deac X Y U V c - cdea X Y U V c
      = (1 - Y) * ((c + 2) * (1 + V * X) - 2 * X * (2 + c * (U * V))) := by
  unfold deac cdea
  ring

/-- Bound CDEA <= c*W when a >= 1 (X <= 1/2), e >= 2 encoded by
0 <= Y, and c, U, V nonnegative. -/
theorem cdea_le_cW {X Y U V c : ℝ}
    (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2) (hY0 : 0 ≤ Y)
    (hc : 0 ≤ c) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    cdea X Y U V c ≤ c * (U * V) := by
  rw [cdea_eq_closed]
  have hXY : X * (2 - Y) ≤ 1 := by
    nlinarith [mul_nonneg hX0 hY0]
  have hcW : 0 ≤ c * (U * V) := mul_nonneg hc (mul_nonneg hU hV)
  have h1 : c * (U * V) * X * (2 - Y) ≤ c * (U * V) := by
    have h := mul_le_mul_of_nonneg_left hXY hcW
    nlinarith [h]
  have h2 : 0 ≤ (c + 2) * X * V :=
    mul_nonneg (mul_nonneg (by linarith) hX0) hV
  linarith

/-- Case r >= 4, k >= 9: ACDE(t=4) partner (Y' = 1/8, V' = 81/16,
W = (3/2)^k >= (3/2)^9) strictly beats c*W >= CDEA. -/
theorem acde4_gt_cW {Xp W c : ℝ}
    (hXp0 : 0 ≤ Xp) (hW : 19683 / 512 ≤ W)
    (hc1 : 8 / 9 ≤ c) (hc2 : c < 2) :
    c * W < W * (2 * c - (1 / 8) * ((c + 2) - 2 * Xp))
      + 2 - (c + 2) * (81 / 16) := by
  have hW0 : 0 ≤ W := by linarith
  nlinarith [mul_nonneg (show (0:ℝ) ≤ W - 19683 / 512 by linarith)
      (show (0:ℝ) ≤ 7 * c - 38 / 9 by linarith),
    mul_nonneg hW0 hXp0]

/-- Case r <= 3, k >= 5: ACDE(t=3) gap c*(W - 9/4) - 5/2 >= 9/4
for W = (3/2)^k >= (3/2)^5 = 243/32 and c >= 8/9. -/
theorem acde3_gap {W c : ℝ} (hW : 243 / 32 ≤ W) (hc : 8 / 9 ≤ c) :
    9 / 4 ≤ c * (W - 9 / 4) - 5 / 2 := by
  nlinarith [mul_nonneg (show (0:ℝ) ≤ c - 8 / 9 by linarith)
    (show (0:ℝ) ≤ W - 243 / 32 by linarith)]

/-- Case k <= 8, a >= 8: same-s DEAC - CDEA > 0, via the DD
factorization with Y <= 1/2 (g >= 1), X <= 1/256 (a >= 8),
W = (3/2)^k <= (3/2)^8 = 6561/256, 8/9 <= c < 2. -/
theorem deac_gt_cdea {X Y V W c : ℝ}
    (hX0 : 0 ≤ X) (hX : X ≤ 1 / 256) (hY : Y ≤ 1 / 2)
    (hV : 0 ≤ V) (hW0 : 0 ≤ W) (hW : W ≤ 6561 / 256)
    (hc1 : 8 / 9 ≤ c) (hc2 : c < 2) :
    0 < (1 - Y) * ((c + 2) * (1 + V * X) - 2 * X * (2 + c * W)) := by
  have hXW : X * W ≤ (1 / 256) * (6561 / 256) :=
    mul_le_mul hX hW hW0 (by norm_num)
  have hXc : X * c ≤ (1 / 256) * 2 :=
    mul_le_mul hX (le_of_lt hc2) (by linarith) (by norm_num)
  have hVX : 0 ≤ V * X := mul_nonneg hV hX0
  have hbracket : 0 < (c + 2) * (1 + V * X) - 2 * X * (2 + c * W) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ c + 2 by linarith) hVX,
      mul_nonneg hX0 hW0,
      mul_nonneg (show (0:ℝ) ≤ 2 - c by linarith) (mul_nonneg hX0 hW0)]
  exact mul_pos (by linarith) hbracket

/-- Sharpness arithmetic: the ACDE(4) bracket at W = (3/2)^9 is
<= 4/13 = c/(c+2) at c = 8/9. -/
theorem acde4_bracket_le : (1:ℝ) / 8 + (81 / 16) / (19683 / 512) ≤ 4 / 13 := by
  norm_num

end CollatzConjecture.CdeaDeltaNegOneStage1
