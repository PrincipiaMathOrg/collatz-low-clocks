import Mathlib

/-!
[lean-b] Assembly of lean-785d1ef3a00b: stage1 (66b0efcd) +
identities (8f65e413) inlined private (landed-file import risk,
cf. QBCdeaMaxOverSBox missing on runner 38eccba5). Abstract vals()
order values; beta identification caller hypothesis, NOT established;
uniform/Q(B) not established until this lands clean.
-/

namespace CollatzConjecture.UniformDeltaNegAssembly

noncomputable def acdeVal (c X Y U V : ℝ) : ℝ :=
  (1 - X) * (-2 * Y * U * V) + (1 - Y) * c * U * V
    + (1 - U) * (-c * V) + (1 - V) * 2

noncomputable def cdeaVal (c X Y U V : ℝ) : ℝ :=
  (1 - Y) * c * U * V * X + (1 - U) * (-c * V * X)
    + (1 - V) * 2 * X + (1 - X) * (-2)

noncomputable def deacVal (c X Y U V : ℝ) : ℝ :=
  (1 - U) * (-c * V * X * Y) + (1 - V) * 2 * X * Y
    + (1 - X) * (-2 * Y) + (1 - Y) * c

noncomputable def eacdVal (c X Y U V : ℝ) : ℝ :=
  (1 - V) * 2 * X * Y * U + (1 - X) * (-2 * Y * U)
    + (1 - Y) * c * U + (1 - U) * (-c)

/-- CDEA closed form (run49): X*(c*W*(2-Y)-(c+2)*V+4)-2, W=U*V. -/
private theorem cdea_closed (c X Y U V : ℝ) :
    cdeaVal c X Y U V
      = X * (c * (U * V) * (2 - Y) - (c + 2) * V + 4) - 2 := by
  unfold cdeaVal; ring

/-- DEAC(s) gap identity (run49). -/
private theorem deac_gap (c X Y U V : ℝ) :
    deacVal c X Y U V - cdeaVal c X Y U V
      = (1 - Y) * ((c + 2) * (1 + V * X) - 2 * X * (2 + c * (U * V))) := by
  unfold deacVal cdeaVal; ring

/-- ACDE closed form in W=U*V. -/
private theorem acde_closed (c X Y U V : ℝ) :
    acdeVal c X Y U V
      = (U * V) * (2 * c - c * Y - 2 * Y + 2 * X * Y)
        - (c + 2) * V + 2 := by
  unfold acdeVal; ring

/-- Partner ACDE(t) gap, abstract: t-variables Xt Yt Ut Vt with
    Ut*Vt = U*V (=W) and Vt = V*rho supplied by caller
    (rho=(2/3)^(j-i) at t=m+i in the consumer). -/
private theorem acde_partner_gap {c X Y U V Xt Yt Ut Vt rho : ℝ}
    (hW : Ut * Vt = U * V) (hVt : Vt = V * rho) :
    acdeVal c Xt Yt Ut Vt - cdeaVal c X Y U V
      = (U * V) * (2 * c - c * Yt - 2 * Yt + 2 * Xt * Yt)
        - (c + 2) * (V * rho) + 2
        - (X * (c * (U * V) * (2 - Y) - (c + 2) * V + 4) - 2) := by
  rw [acde_closed, cdea_closed, hW, hVt]

/-- EACD closed form (sympy expand verified 2026-12-19 lean-b). -/
private theorem eacd_closed (c X Y U V : ℝ) :
    eacdVal c X Y U V
      = -2 * U * V * X * Y + 4 * U * X * Y - U * Y * c
        - 2 * U * Y + 2 * U * c - c := by
  unfold eacdVal; ring

/-- DEAC closed form (sympy expand verified 2026-12-19 lean-b). -/
private theorem deac_closed (c X Y U V : ℝ) :
    deacVal c X Y U V
      = U * V * X * Y * c - V * X * Y * c - 2 * V * X * Y
        + 4 * X * Y - Y * c - 2 * Y + c := by
  unfold deacVal; ring


/-- Case B bracket identity (d=0, U=1, W=V). -/
private theorem deac_bracket_d0 (c V X : ℝ) :
    (c + 2) * (1 + V * X) - 2 * X * (2 + c * V)
      = (c + 2) - 4 * X + V * X * (2 - c) := by ring

/-- Case B positivity: bracket >= c > 0 for X<=1/2, V>=0, 0<=X, c<2. -/
private theorem deac_bracket_d0_pos {c V X : ℝ}
    (hc : 2 / 3 ≤ c) (hc2 : c < 2) (hV : 0 ≤ V)
    (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2) :
    0 < (c + 2) * (1 + V * X) - 2 * X * (2 + c * V) := by
  rw [deac_bracket_d0]
  have h : 0 ≤ V * X * (2 - c) :=
    mul_nonneg (mul_nonneg hV hX0) (by linarith)
  linarith

/-- Case C bracket identity ((j,d)=(4,1), U=3/2, W=(3/2)*V). -/
private theorem deac_bracket_41 (c V X : ℝ) :
    (c + 2) * (1 + V * X) - 2 * X * (2 + c * ((3 / 2) * V))
      = (c + 2) - 4 * X + V * X * (2 - 2 * c) := by ring

/-- Case C positivity for c<=1: bracket >= c > 0. -/
private theorem deac_bracket_41_pos {c V X : ℝ}
    (hc : 2 / 3 ≤ c) (hc1 : c ≤ 1) (hV : 0 ≤ V)
    (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2) :
    0 < (c + 2) * (1 + V * X) - 2 * X * (2 + c * ((3 / 2) * V)) := by
  rw [deac_bracket_41]
  have h : 0 ≤ V * X * (2 - 2 * c) :=
    mul_nonneg (mul_nonneg hV hX0) (by linarith)
  linarith

/-- Case D: c - (c+2)*(2/3)^d + 2/W > 0 for c>=2/3, d>=5, W>0. -/
private theorem caseD_pos {c W : ℝ} {d : ℕ}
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
private theorem caseA_slope_ge {rho X B : ℝ}
    (hrho : rho ≤ 8 / 27) (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2)
    (hB : -2 ≤ B) :
    125 / 216 ≤ 15 / 8 - rho + X * B := by
  have h : -(1 : ℝ) ≤ X * B := by
    nlinarith [mul_nonneg hX0 (show (0 : ℝ) ≤ B + 2 by linarith)]
  linarith

/-- Case A X=0 endpoint: 1 - (8/3)*rho >= 17/81 given rho<=8/27. -/
private theorem caseA_endpoint0 {rho : ℝ} (hrho : rho ≤ 8 / 27) :
    17 / 81 ≤ 1 - (8 / 3) * rho := by linarith

/-- Case A X=1/2 endpoint E(j,d) > 0 for j>=1, j+d>=6, where
    E = 1/3 - 9*(2/3)^(j+d) + (4/3)*2^-j + (4/3)*(2/3)^d
    (division-free form). -/
private theorem caseA_E_pos {j d : ℕ} (hj : 1 ≤ j) (hjd : 6 ≤ j + d) :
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
private theorem affine_pos_of_slope {G slope c : ℝ}
    (hslope : 0 < slope) (hc : 2 / 3 ≤ c)
    (hG : 0 < G) : 0 < G + slope * (c - 2 / 3) := by
  have h : 0 ≤ slope * (c - 2 / 3) :=
    mul_nonneg (le_of_lt hslope) (by linarith)
  linarith

/-- Case A c=2/3 endpoint interpolation identity:
    1-(8/3)rho+X*B0+(4-4X)/W
      = (1-2X)*(1-(8/3)rho) + 2X*(1-(8/3)rho+B0/2) + (4-4X)/W. -/
private theorem caseA_endpoint_interp (rho X B0 W : ℝ) :
    1 - (8 / 3) * rho + X * B0 + (4 - 4 * X) / W
      = (1 - 2 * X) * (1 - (8 / 3) * rho)
        + 2 * X * (1 - (8 / 3) * rho + B0 / 2)
        + (4 - 4 * X) / W := by ring

/-- Case A c=2/3 endpoint positivity from endpoint0>=17/81,
    E>0, 0<=X<=1/2, W>0. -/
private theorem caseA_endpoint_pos {rho X B0 W : ℝ}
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



/-- ACDE(m+3) gap formula (run49), partner i=3. -/
private theorem acde_gap_three {m j a d : ℕ} {c : ℝ}
    (haj : 3 ≤ a + j) (hjd : 3 ≤ j + d) :
    acdeVal c ((1 / 2 : ℝ) ^ (a + j - 3)) ((1 / 2 : ℝ) ^ 3)
        ((3 / 2 : ℝ) ^ (j + d - 3)) ((3 / 2 : ℝ) ^ (m + 3))
      - cdeaVal c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ j)
          ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ (m + j))
      = (3 / 2 : ℝ) ^ (m + j + d)
          * (15 * c / 8 - 1 / 4 - (c + 2) * (2 / 3 : ℝ) ^ (j + d - 3)
            + (1 / 2 : ℝ) ^ a
              * (2 * (1 / 2 : ℝ) ^ j - c * (2 - (1 / 2 : ℝ) ^ j)
                + (c + 2) * (2 / 3 : ℝ) ^ d))
        + (4 - 4 * (1 / 2 : ℝ) ^ a) := by
  have hUtVt : (3 / 2 : ℝ) ^ (j + d - 3) * (3 / 2 : ℝ) ^ (m + 3)
      = (3 / 2 : ℝ) ^ (m + j + d) := by
    rw [← pow_add]; congr 1; omega
  have hUV : (3 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ (m + j)
      = (3 / 2 : ℝ) ^ (m + j + d) := by
    rw [← pow_add]; congr 1; omega
  have h1 : (3 / 2 : ℝ) ^ (j + d - 3) * (2 / 3 : ℝ) ^ (j + d - 3) = 1 := by
    rw [← mul_pow]; norm_num
  have hVt : (3 / 2 : ℝ) ^ (m + 3)
      = (3 / 2 : ℝ) ^ (m + j + d) * (2 / 3 : ℝ) ^ (j + d - 3) := by
    have h : (3 / 2 : ℝ) ^ (m + j + d) * (2 / 3 : ℝ) ^ (j + d - 3)
        = (3 / 2 : ℝ) ^ (m + 3) := by
      rw [show m + j + d = (m + 3) + (j + d - 3) by omega, pow_add]
      calc (3 / 2 : ℝ) ^ (m + 3) * (3 / 2 : ℝ) ^ (j + d - 3)
            * (2 / 3 : ℝ) ^ (j + d - 3)
          = (3 / 2 : ℝ) ^ (m + 3)
            * ((3 / 2 : ℝ) ^ (j + d - 3) * (2 / 3 : ℝ) ^ (j + d - 3)) := by
            ring
        _ = (3 / 2 : ℝ) ^ (m + 3) := by rw [h1, mul_one]
    exact h.symm
  have h2 : (3 / 2 : ℝ) ^ d * (2 / 3 : ℝ) ^ d = 1 := by
    rw [← mul_pow]; norm_num
  have hV : (3 / 2 : ℝ) ^ (m + j)
      = (3 / 2 : ℝ) ^ (m + j + d) * (2 / 3 : ℝ) ^ d := by
    have h : (3 / 2 : ℝ) ^ (m + j + d) * (2 / 3 : ℝ) ^ d
        = (3 / 2 : ℝ) ^ (m + j) := by
      rw [show m + j + d = (m + j) + d by omega, pow_add]
      calc (3 / 2 : ℝ) ^ (m + j) * (3 / 2 : ℝ) ^ d * (2 / 3 : ℝ) ^ d
          = (3 / 2 : ℝ) ^ (m + j)
            * ((3 / 2 : ℝ) ^ d * (2 / 3 : ℝ) ^ d) := by ring
        _ = (3 / 2 : ℝ) ^ (m + j) := by rw [h2, mul_one]
    exact h.symm
  have hXt : (1 / 2 : ℝ) ^ (a + j - 3)
      = 8 * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ j) := by
    have h3 : (1 / 2 : ℝ) ^ (a + j)
        = (1 / 2 : ℝ) ^ (a + j - 3) * (1 / 2 : ℝ) ^ 3 := by
      rw [← pow_add]; congr 1; omega
    have h4 : (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ j
        = (1 / 2 : ℝ) ^ (a + j) := by rw [← pow_add]
    norm_num at h3
    linarith [h3, h4]
  rw [acde_closed, cdea_closed, hUtVt, hUV, hVt, hV, hXt]
  norm_num
  ring

/-- ACDE(m+2) gap, case D specialization (j,a)=(1,1), d>=5. -/
private theorem acde_gap_two_caseD {m d : ℕ} {c : ℝ} (hd : 5 ≤ d) :
    acdeVal c ((1 / 2 : ℝ) ^ (1 + 1 - 2)) ((1 / 2 : ℝ) ^ 2)
        ((3 / 2 : ℝ) ^ (1 + d - 2)) ((3 / 2 : ℝ) ^ (m + 2))
      - cdeaVal c ((1 / 2 : ℝ) ^ 1) ((1 / 2 : ℝ) ^ 1)
          ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ (m + 1))
      = (3 / 2 : ℝ) ^ (m + 1 + d) * (c - (c + 2) * (2 / 3 : ℝ) ^ d)
        + 2 := by
  have hUtVt : (3 / 2 : ℝ) ^ (1 + d - 2) * (3 / 2 : ℝ) ^ (m + 2)
      = (3 / 2 : ℝ) ^ (m + 1 + d) := by
    rw [← pow_add]; congr 1; omega
  have hUV : (3 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ (m + 1)
      = (3 / 2 : ℝ) ^ (m + 1 + d) := by
    rw [← pow_add]; congr 1; omega
  have h1 : (3 / 2 : ℝ) ^ (1 + d - 2) * (2 / 3 : ℝ) ^ (1 + d - 2) = 1 := by
    rw [← mul_pow]; norm_num
  have hVt : (3 / 2 : ℝ) ^ (m + 2)
      = (3 / 2 : ℝ) ^ (m + 1 + d) * (2 / 3 : ℝ) ^ (1 + d - 2) := by
    have h : (3 / 2 : ℝ) ^ (m + 1 + d) * (2 / 3 : ℝ) ^ (1 + d - 2)
        = (3 / 2 : ℝ) ^ (m + 2) := by
      rw [show m + 1 + d = (m + 2) + (1 + d - 2) by omega, pow_add]
      calc (3 / 2 : ℝ) ^ (m + 2) * (3 / 2 : ℝ) ^ (1 + d - 2)
            * (2 / 3 : ℝ) ^ (1 + d - 2)
          = (3 / 2 : ℝ) ^ (m + 2)
            * ((3 / 2 : ℝ) ^ (1 + d - 2)
              * (2 / 3 : ℝ) ^ (1 + d - 2)) := by ring
        _ = (3 / 2 : ℝ) ^ (m + 2) := by rw [h1, mul_one]
    exact h.symm
  have h2 : (3 / 2 : ℝ) ^ d * (2 / 3 : ℝ) ^ d = 1 := by
    rw [← mul_pow]; norm_num
  have hV : (3 / 2 : ℝ) ^ (m + 1)
      = (3 / 2 : ℝ) ^ (m + 1 + d) * (2 / 3 : ℝ) ^ d := by
    have h : (3 / 2 : ℝ) ^ (m + 1 + d) * (2 / 3 : ℝ) ^ d
        = (3 / 2 : ℝ) ^ (m + 1) := by
      rw [show m + 1 + d = (m + 1) + d by omega, pow_add]
      calc (3 / 2 : ℝ) ^ (m + 1) * (3 / 2 : ℝ) ^ d * (2 / 3 : ℝ) ^ d
          = (3 / 2 : ℝ) ^ (m + 1)
            * ((3 / 2 : ℝ) ^ d * (2 / 3 : ℝ) ^ d) := by ring
        _ = (3 / 2 : ℝ) ^ (m + 1) := by rw [h2, mul_one]
    exact h.symm
  have hrho : (2 / 3 : ℝ) ^ (1 + d - 2) = (3 / 2) * (2 / 3 : ℝ) ^ d := by
    rw [show 1 + d - 2 = d - 1 by omega,
      show d = (d - 1) + 1 by omega, pow_succ]
    ring
    rw [show 1 + (d - 1) - 1 = d - 1 by omega]
  rw [acde_closed, cdea_closed, hUtVt, hUV, hVt, hV, hrho]
  norm_num
  ring

/-- Uniform bound: if CDEA(s) strictly beats every partner
    ACDE/DEAC/EACD value at t=m+i, i<=j+a, i<=j+d (i.e.
    t in [m, min(r,k)]), with c in [2/3,2), then j<=3 and d<=4.
    Abstract vals() order values; beta identification is a caller
    hypothesis, NOT established. -/
theorem uniform_j_le_three_d_le_four {m j a d : ℕ} {c : ℝ}
    (hm : 1 ≤ m) (hj : 1 ≤ j) (ha : 1 ≤ a)
    (hc : 2 / 3 ≤ c) (hc2 : c < 2)
    (hlt : ∀ i : ℕ, i ≤ j + a → i ≤ j + d →
      acdeVal c ((1 / 2 : ℝ) ^ (a + j - i)) ((1 / 2 : ℝ) ^ i)
          ((3 / 2 : ℝ) ^ (j + d - i)) ((3 / 2 : ℝ) ^ (m + i))
        < cdeaVal c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ j)
            ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ (m + j))
      ∧ deacVal c ((1 / 2 : ℝ) ^ (a + j - i)) ((1 / 2 : ℝ) ^ i)
          ((3 / 2 : ℝ) ^ (j + d - i)) ((3 / 2 : ℝ) ^ (m + i))
        < cdeaVal c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ j)
            ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ (m + j))
      ∧ eacdVal c ((1 / 2 : ℝ) ^ (a + j - i)) ((1 / 2 : ℝ) ^ i)
          ((3 / 2 : ℝ) ^ (j + d - i)) ((3 / 2 : ℝ) ^ (m + i))
        < cdeaVal c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ j)
            ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ (m + j))) :
    j ≤ 3 ∧ d ≤ 4 := by
  by_contra hcon
  push_neg at hcon
  have hX0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a := by positivity
  have hXle : (1 / 2 : ℝ) ^ a ≤ 1 / 2 := by
    have h := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) ≤ 1 by norm_num) ha
    simpa using h
  have hYlt : (1 / 2 : ℝ) ^ j < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hW : (0 : ℝ) < (3 / 2 : ℝ) ^ (m + j + d) := by positivity
  by_cases hd0 : d = 0
  · -- Case B: DEAC(s) gap > 0
    subst hd0
    have hdeac := (hlt j (by omega) (by omega)).2.1
    simp only [Nat.add_sub_cancel, Nat.add_zero, Nat.sub_self] at hdeac
    have hgap := deac_gap c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ j)
      ((3 / 2 : ℝ) ^ 0) ((3 / 2 : ℝ) ^ (m + j))
    simp only [pow_zero, one_mul] at hgap
    have hbracket : 0 < (c + 2) * (1 + (3 / 2 : ℝ) ^ (m + j)
          * (1 / 2 : ℝ) ^ a)
        - 2 * (1 / 2 : ℝ) ^ a * (2 + c * (3 / 2 : ℝ) ^ (m + j)) :=
      deac_bracket_d0_pos hc hc2 (by positivity) hX0 hXle
    have hpos : 0 < deacVal c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ j)
          ((3 / 2 : ℝ) ^ 0) ((3 / 2 : ℝ) ^ (m + j))
        - cdeaVal c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ j)
          ((3 / 2 : ℝ) ^ 0) ((3 / 2 : ℝ) ^ (m + j)) := by
      simp only [pow_zero]
      rw [hgap]
      exact mul_pos (by linarith) hbracket
    linarith
  · by_cases hjd6 : 6 ≤ j + d
    · by_cases h11 : j = 1 ∧ a = 1
      · -- Case D: (j,a)=(1,1), d>=5, ACDE(m+2)
        obtain ⟨rfl, rfl⟩ := h11
        have hd5 : 5 ≤ d := by omega
        have hacde := (hlt 2 (by omega) (by omega)).1
        have hgap := acde_gap_two_caseD (m := m) (d := d) (c := c) hd5
        have hW' : (0 : ℝ) < (3 / 2 : ℝ) ^ (m + 1 + d) := by positivity
        have hcase := caseD_pos hc hd5 hW'
        have hpos : 0 < (3 / 2 : ℝ) ^ (m + 1 + d)
            * (c - (c + 2) * (2 / 3 : ℝ) ^ d) + 2 := by
          have h2W : (3 / 2 : ℝ) ^ (m + 1 + d)
              * (2 / (3 / 2 : ℝ) ^ (m + 1 + d)) = 2 := by
            have hne : (3 / 2 : ℝ) ^ (m + 1 + d) ≠ 0 := ne_of_gt hW'
            field_simp
          have hmul := mul_pos hW' hcase
          rw [mul_add, h2W] at hmul
          exact hmul
        linarith
      · -- Case A: j+d>=6, a+j>=3, ACDE(m+3)
        have haj3 : 3 ≤ a + j := by omega
        have hacde := (hlt 3 (by omega) (by omega)).1
        have hgap := acde_gap_three (m := m) (j := j) (a := a) (d := d)
          (c := c) haj3 (by omega)
        have hrho : (2 / 3 : ℝ) ^ (j + d - 3) ≤ 8 / 27 := by
          have h := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 2 / 3 by norm_num)
            (show (2 / 3 : ℝ) ≤ 1 by norm_num)
            (show 3 ≤ j + d - 3 by omega)
          norm_num at h
          exact h
        have hrho_eq : (2 / 3 : ℝ) ^ (j + d)
            = (8 / 27) * (2 / 3 : ℝ) ^ (j + d - 3) := by
          rw [show j + d = 3 + (j + d - 3) by omega, pow_add]
          norm_num
        have hEpos := caseA_E_pos hj hjd6
        have hE : 0 < 1 - (8 / 3) * (2 / 3 : ℝ) ^ (j + d - 3)
            + (-4 / 3 + (8 / 3) * ((1 / 2 : ℝ) ^ j
              + (2 / 3 : ℝ) ^ d)) / 2 := by
          linarith [hEpos, hrho_eq]
        have hG : 0 < 1 - (8 / 3) * (2 / 3 : ℝ) ^ (j + d - 3)
            + (1 / 2 : ℝ) ^ a
              * (-4 / 3 + (8 / 3) * ((1 / 2 : ℝ) ^ j
                + (2 / 3 : ℝ) ^ d))
            + (4 - 4 * (1 / 2 : ℝ) ^ a) / (3 / 2 : ℝ) ^ (m + j + d) :=
          caseA_endpoint_pos hrho hX0 hXle hW hE
        have hslope : 0 < 15 / 8 - (2 / 3 : ℝ) ^ (j + d - 3)
            + (1 / 2 : ℝ) ^ a
              * (-(2 - (1 / 2 : ℝ) ^ j) + (2 / 3 : ℝ) ^ d) := by
          have hB : (-2 : ℝ) ≤ -(2 - (1 / 2 : ℝ) ^ j)
              + (2 / 3 : ℝ) ^ d := by
            have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
            have h2 : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ d := by positivity
            linarith
          have h := caseA_slope_ge hrho hX0 hXle hB
          linarith
        have hgap_eq : acdeVal c ((1 / 2 : ℝ) ^ (a + j - 3))
              ((1 / 2 : ℝ) ^ 3) ((3 / 2 : ℝ) ^ (j + d - 3))
              ((3 / 2 : ℝ) ^ (m + 3))
            - cdeaVal c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ j)
              ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ (m + j))
            = (3 / 2 : ℝ) ^ (m + j + d)
              * ((1 - (8 / 3) * (2 / 3 : ℝ) ^ (j + d - 3)
                  + (1 / 2 : ℝ) ^ a
                    * (-4 / 3 + (8 / 3) * ((1 / 2 : ℝ) ^ j
                      + (2 / 3 : ℝ) ^ d))
                  + (4 - 4 * (1 / 2 : ℝ) ^ a)
                    / (3 / 2 : ℝ) ^ (m + j + d))
                + (15 / 8 - (2 / 3 : ℝ) ^ (j + d - 3)
                  + (1 / 2 : ℝ) ^ a
                    * (-(2 - (1 / 2 : ℝ) ^ j) + (2 / 3 : ℝ) ^ d))
                  * (c - 2 / 3)) := by
          rw [hgap]
          have hne : (3 / 2 : ℝ) ^ (m + j + d) ≠ 0 := ne_of_gt hW
          field_simp
          ring
        have hpos : 0 < acdeVal c ((1 / 2 : ℝ) ^ (a + j - 3))
              ((1 / 2 : ℝ) ^ 3) ((3 / 2 : ℝ) ^ (j + d - 3))
              ((3 / 2 : ℝ) ^ (m + 3))
            - cdeaVal c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ j)
              ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ (m + j)) := by
          rw [hgap_eq]
          apply mul_pos hW
          have hnn : 0 ≤ (15 / 8 - (2 / 3 : ℝ) ^ (j + d - 3)
              + (1 / 2 : ℝ) ^ a
                * (-(2 - (1 / 2 : ℝ) ^ j) + (2 / 3 : ℝ) ^ d))
              * (c - 2 / 3) :=
            mul_nonneg (le_of_lt hslope) (by linarith)
          linarith
        linarith
    · -- Case C: (j,d)=(4,1)
      have hj4 : j = 4 := by omega
      have hd1 : d = 1 := by omega
      subst hj4; subst hd1
      by_cases hc1 : c ≤ 1
      · have hdeac : deacVal c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ 4)
              ((3 / 2 : ℝ) ^ 1) ((3 / 2 : ℝ) ^ (m + 4))
            < cdeaVal c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ 4)
              ((3 / 2 : ℝ) ^ 1) ((3 / 2 : ℝ) ^ (m + 4)) :=
          (hlt 4 (by omega) (by omega)).2.1
        have hgap := deac_gap c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ 4)
          ((3 / 2 : ℝ) ^ 1) ((3 / 2 : ℝ) ^ (m + 4))
        have hbracket : 0 < (c + 2)
              * (1 + (3 / 2 : ℝ) ^ (m + 4) * (1 / 2 : ℝ) ^ a)
            - 2 * (1 / 2 : ℝ) ^ a
              * (2 + c * ((3 / 2) * (3 / 2 : ℝ) ^ (m + 4))) :=
          deac_bracket_41_pos hc hc1 (by positivity) hX0 hXle
        have hY4 : (1 / 2 : ℝ) ^ 4 < 1 := by norm_num
        have hpos : 0 < deacVal c ((1 / 2 : ℝ) ^ a)
              ((1 / 2 : ℝ) ^ 4) ((3 / 2 : ℝ) ^ 1)
              ((3 / 2 : ℝ) ^ (m + 4))
            - cdeaVal c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ 4)
              ((3 / 2 : ℝ) ^ 1) ((3 / 2 : ℝ) ^ (m + 4)) := by
          rw [hgap]
          apply mul_pos (by linarith)
          simpa [pow_one] using hbracket
        linarith
      · have hacde := (hlt 3 (by omega) (by omega)).1
        have hgap := acde_gap_three (m := m) (j := 4) (a := a) (d := 1)
          (c := c) (by omega) (by omega)
        have hW' : (0 : ℝ) < (3 / 2 : ℝ) ^ (m + 4 + 1) := by positivity
        have hgap_eq : acdeVal c ((1 / 2 : ℝ) ^ (a + 4 - 3))
              ((1 / 2 : ℝ) ^ 3) ((3 / 2 : ℝ) ^ (4 + 1 - 3))
              ((3 / 2 : ℝ) ^ (m + 3))
            - cdeaVal c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ 4)
              ((3 / 2 : ℝ) ^ 1) ((3 / 2 : ℝ) ^ (m + 4))
            = (3 / 2 : ℝ) ^ (m + 4 + 1)
              * (7 / 24 + 3 * (1 / 2 : ℝ) ^ a / 16
                + (103 / 72 - 61 * (1 / 2 : ℝ) ^ a / 48) * (c - 1))
              + (4 - 4 * (1 / 2 : ℝ) ^ a) := by
          rw [hgap]
          norm_num
          ring
        have hslope : 0 < 103 / 72 - 61 * (1 / 2 : ℝ) ^ a / 48 := by
          linarith
        have hpos : 0 < acdeVal c ((1 / 2 : ℝ) ^ (a + 4 - 3))
              ((1 / 2 : ℝ) ^ 3) ((3 / 2 : ℝ) ^ (4 + 1 - 3))
              ((3 / 2 : ℝ) ^ (m + 3))
            - cdeaVal c ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ 4)
              ((3 / 2 : ℝ) ^ 1) ((3 / 2 : ℝ) ^ (m + 4)) := by
          rw [hgap_eq]
          have hnn : 0 ≤ (103 / 72 - 61 * (1 / 2 : ℝ) ^ a / 48)
              * (c - 1) :=
            mul_nonneg (le_of_lt hslope) (by linarith)
          have hmul : 0 < (3 / 2 : ℝ) ^ (m + 4 + 1)
              * (7 / 24 + 3 * (1 / 2 : ℝ) ^ a / 16
                + (103 / 72 - 61 * (1 / 2 : ℝ) ^ a / 48) * (c - 1)) :=
            mul_pos hW' (by linarith)
          linarith
        linarith

end CollatzConjecture.UniformDeltaNegAssembly
