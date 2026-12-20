import Mathlib

/-!
[lean-b] Stage 1 of lean-785d1ef3a00b (uniform j<=3, d<=4 for
delta=-m CDEA exceptions, c>=2/3; paper/script
audit/verify_thinking_k_run49_uniform.py).  Abstract case brackets
only: identification of these expressions with the vals() order
values, the ACDE gap identity, and the final assembly are caller
hypotheses / later stages, NOT established here.
-/

namespace CollatzConjecture.UniformDeltaNegStage1

/-- Case B bracket identity (d=0, U=1, W=V). -/
theorem deac_bracket_d0 (c V X : ℝ) :
    (c + 2) * (1 + V * X) - 2 * X * (2 + c * V)
      = (c + 2) - 4 * X + V * X * (2 - c) := by ring

/-- Case B positivity: bracket >= c > 0 for X<=1/2, V>=0, 0<=X, c<2. -/
theorem deac_bracket_d0_pos {c V X : ℝ}
    (hc : 2 / 3 ≤ c) (hc2 : c < 2) (hV : 0 ≤ V)
    (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2) :
    0 < (c + 2) * (1 + V * X) - 2 * X * (2 + c * V) := by
  rw [deac_bracket_d0]
  have h : 0 ≤ V * X * (2 - c) :=
    mul_nonneg (mul_nonneg hV hX0) (by linarith)
  linarith

/-- Case C bracket identity ((j,d)=(4,1), U=3/2, W=(3/2)*V). -/
theorem deac_bracket_41 (c V X : ℝ) :
    (c + 2) * (1 + V * X) - 2 * X * (2 + c * ((3 / 2) * V))
      = (c + 2) - 4 * X + V * X * (2 - 2 * c) := by ring

/-- Case C positivity for c<=1: bracket >= c > 0. -/
theorem deac_bracket_41_pos {c V X : ℝ}
    (hc : 2 / 3 ≤ c) (hc1 : c ≤ 1) (hV : 0 ≤ V)
    (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2) :
    0 < (c + 2) * (1 + V * X) - 2 * X * (2 + c * ((3 / 2) * V)) := by
  rw [deac_bracket_41]
  have h : 0 ≤ V * X * (2 - 2 * c) :=
    mul_nonneg (mul_nonneg hV hX0) (by linarith)
  linarith

/-- Case D: c - (c+2)*(2/3)^d + 2/W > 0 for c>=2/3, d>=5, W>0. -/
theorem caseD_pos {c W : ℝ} {d : ℕ}
    (hc : 2 / 3 ≤ c) (hd : 5 ≤ d) (hW : 0 < W) :
    0 < c - (c + 2) * (2 / 3 : ℝ) ^ d + 2 / W := by
  have hpow : (2 / 3 : ℝ) ^ d ≤ (2 / 3 : ℝ) ^ 5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  have hc2 : (0 : ℝ) ≤ c + 2 := by linarith
  have h1 : (c + 2) * (2 / 3 : ℝ) ^ d ≤ (c + 2) * (32 / 243) := by
    have := mul_le_mul_of_nonneg_left hpow hc2
    norm_num at this ⊢
    linarith [this]
  have h2 : (0 : ℝ) < 2 / W := by positivity
  linarith

/-- Case A slope bound: 15/8 - rho + X*B >= 125/216 given
    (equality at rho=8/27,X=1/2,B=-2; consumer slope>0 follows)
    rho<=8/27, 0<=X<=1/2, -2<=B. -/
theorem caseA_slope_ge {rho X B : ℝ}
    (hrho : rho ≤ 8 / 27) (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2)
    (hB : -2 ≤ B) :
    125 / 216 ≤ 15 / 8 - rho + X * B := by
  have h : -(1 : ℝ) ≤ X * B := by
    nlinarith [mul_nonneg hX0 (show (0 : ℝ) ≤ B + 2 by linarith)]
  linarith

/-- Case A X=0 endpoint: 1 - (8/3)*rho >= 17/81 given rho<=8/27. -/
theorem caseA_endpoint0 {rho : ℝ} (hrho : rho ≤ 8 / 27) :
    17 / 81 ≤ 1 - (8 / 3) * rho := by linarith

/-- Case A X=1/2 endpoint E(j,d) > 0 for j>=1, j+d>=6, where
    E = 1/3 - 9*(2/3)^(j+d) + (4/3)*2^-j + (4/3)*(2/3)^d
    (division-free form). -/
theorem caseA_E_pos {j d : ℕ} (hj : 1 ≤ j) (hjd : 6 ≤ j + d) :
    0 < 1 / 3 - 9 * (2 / 3 : ℝ) ^ (j + d)
      + (4 / 3) * (1 / 2 : ℝ) ^ j + (4 / 3) * (2 / 3 : ℝ) ^ d := by
  have hsplit : (2 / 3 : ℝ) ^ (j + d) = (2 / 3 : ℝ) ^ j * (2 / 3 : ℝ) ^ d :=
    pow_add _ _ _
  by_cases hj5 : 5 ≤ j
  · have hjpow : (2 / 3 : ℝ) ^ j ≤ (2 / 3 : ℝ) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj5
    have hd0 : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ d := by positivity
    have hcoeff : (0 : ℝ) ≤ (4 / 3 - 9 * (2 / 3 : ℝ) ^ j) * (2 / 3 : ℝ) ^ d :=
      mul_nonneg (by norm_num at hjpow ⊢; linarith) hd0
    have hhalf : (0 : ℝ) ≤ (4 / 3) * (1 / 2 : ℝ) ^ j := by positivity
    rw [hsplit]
    linarith [hcoeff]
  · have hj4 : j ≤ 4 := by omega
    interval_cases j
    · have hd : (2 / 3 : ℝ) ^ d ≤ (2 / 3 : ℝ) ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [hsplit]; norm_num
      nlinarith [hd, pow_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) d]
    · have hd : (2 / 3 : ℝ) ^ d ≤ (2 / 3 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [hsplit]; norm_num
      nlinarith [hd, pow_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) d]
    · have hd : (2 / 3 : ℝ) ^ d ≤ (2 / 3 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [hsplit]; norm_num
      nlinarith [hd, pow_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) d]
    · have hd : (2 / 3 : ℝ) ^ d ≤ (2 / 3 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [hsplit]; norm_num
      nlinarith [hd, pow_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) d]

/-- Affine-in-c positivity: slope>0 and value at 2/3 >0 give
    positivity for c>=2/3 (case A/C consumer form). -/
theorem affine_pos_of_slope {G slope c : ℝ}
    (hslope : 0 < slope) (hc : 2 / 3 ≤ c)
    (hG : 0 < G) : 0 < G + slope * (c - 2 / 3) := by
  have h : 0 ≤ slope * (c - 2 / 3) :=
    mul_nonneg (le_of_lt hslope) (by linarith)
  linarith

/-- Case A c=2/3 endpoint interpolation identity:
    1-(8/3)rho+X*B0+(4-4X)/W
      = (1-2X)*(1-(8/3)rho) + 2X*(1-(8/3)rho+B0/2) + (4-4X)/W. -/
theorem caseA_endpoint_interp (rho X B0 W : ℝ) :
    1 - (8 / 3) * rho + X * B0 + (4 - 4 * X) / W
      = (1 - 2 * X) * (1 - (8 / 3) * rho)
        + 2 * X * (1 - (8 / 3) * rho + B0 / 2)
        + (4 - 4 * X) / W := by ring

/-- Case A c=2/3 endpoint positivity from endpoint0>=17/81,
    E>0, 0<=X<=1/2, W>0. -/
theorem caseA_endpoint_pos {rho X B0 W : ℝ}
    (hrho : rho ≤ 8 / 27) (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2)
    (hW : 0 < W)
    (hE : 0 < 1 - (8 / 3) * rho + B0 / 2) :
    0 < 1 - (8 / 3) * rho + X * B0 + (4 - 4 * X) / W := by
  rw [caseA_endpoint_interp]
  have h0 := caseA_endpoint0 hrho
  have h1 : 0 ≤ (1 - 2 * X) * (1 - (8 / 3) * rho) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ 2 * X * (1 - (8 / 3) * rho + B0 / 2) :=
    mul_nonneg (by linarith) (le_of_lt hE)
  have h3 : 0 < (4 - 4 * X) / W := by
    apply div_pos _ hW; linarith
  linarith


end CollatzConjecture.UniformDeltaNegStage1
