import Mathlib

/-!
[lean-h] Stage1 draft for lean-41846b646e53 W-inclusion delta>=1
(paper n-7579c1593c). Abstract vals formulas from
audit/verify_thinking_e_qb_delta_ge2.py with X=2^-(r-sigma),
Y=2^-(sigma+delta), U=(3/2)^(k-sigma), V=(3/2)^sigma supplied
as abstract reals; power relations are caller hypotheses.
Land2: 0<=X hyp added (land1 6731ad9b failed, stmt false for X<<0).
Q(B)/W-inclusion NOT established by this stage alone.
-/

namespace CollatzConjecture.QBWInclusionStage1

/-- CDEA value in abstract X Y U V. -/
def betaCDEA (c X Y U V : ℝ) : ℝ :=
  (1 - Y) * c * U * V * X + (1 - U) * (-c) * V * X
    + (1 - V) * 2 * X + (1 - X) * (-2)

/-- DEAC value in abstract X Y U V. -/
def betaDEAC (c X Y U V : ℝ) : ℝ :=
  (1 - U) * (-c) * V * X * Y + (1 - V) * 2 * X * Y
    + (1 - X) * (-2) * Y + (1 - Y) * c

/-- ACDE value in abstract X Y U V. -/
def betaACDE (c X Y U V : ℝ) : ℝ :=
  (1 - X) * (-2) * Y * U * V + (1 - Y) * c * U * V
    + (1 - U) * (-c) * V + (1 - V) * 2

/-- EACD value in abstract X Y U V. -/
def betaEACD (c X Y U V : ℝ) : ℝ :=
  (1 - V) * 2 * X * Y * U + (1 - X) * (-2) * Y * U
    + (1 - Y) * c * U + (1 - U) * (-c)

/-- v_sigma(c) = A^(r-sigma) E^sigma D^(k-sigma) (c), abstractly. -/
def vSigma (c X U V : ℝ) : ℝ :=
  -2 + (4 + (-c + 2 * c * U - 2) * V) * X

/-- Step 1 identity: betaCDEA = vSigma - c*Y*U*V*X.
    With power relations Y*U*V*X = 3^k / 2^(k+r+delta),
    independent of sigma, so CDEA differences are delta-free. -/
theorem betaCDEA_eq (c X Y U V : ℝ) :
    betaCDEA c X Y U V = vSigma c X U V - c * Y * U * V * X := by
  unfold betaCDEA vSigma
  ring

/-- Step 4 identity, abstract form: given the s-tuple CDEA value
    expressed via v_s and the same product c*Y*U*V*X (power
    relations at s and sigma), DEAC(sigma) - CDEA(s) is the
    stated convex combination with theta = Y. -/
theorem betaDEAC_sub (c X Y U V cdeaS vS : ℝ)
    (hS : cdeaS = vS - c * Y * U * V * X) :
    betaDEAC c X Y U V - cdeaS
      = (1 - Y) * (c - vS)
        + Y * (betaCDEA c X Y U V - cdeaS) := by
  rw [hS]
  unfold betaDEAC betaCDEA
  ring

/-- Step 2 increment: ACDE at Y/2 (delta+1) minus ACDE at Y,
    minus the CDEA(s) increment (1/2)*c*Y*U*V*X, equals
    (Y/2)*U*V*(1-X)*(2+c) >= 0 when Y,U,V >= 0, X <= 1, c >= -2.
    Hence Delta_ACDE is non-decreasing in delta. -/
theorem acde_increment (c X Y U V : ℝ) :
    (betaACDE c X (Y / 2) U V - betaACDE c X Y U V)
        - (1 / 2) * c * Y * U * V * X
      = (Y / 2) * U * V * (1 - X) * (2 + c) := by
  unfold betaACDE
  ring

theorem acde_increment_nonneg {c X Y U V : ℝ}
    (hY : 0 ≤ Y) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hX : X ≤ 1) (hc : -2 ≤ c) :
    0 ≤ (betaACDE c X (Y / 2) U V - betaACDE c X Y U V)
        - (1 / 2) * c * Y * U * V * X := by
  rw [acde_increment]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (by linarith) hU) hV) (by linarith)) (by linarith)

/-- Step 3 increment: EACD at Y/2 minus EACD at Y, minus the
    CDEA(s) increment, equals
    (Y/2) * ((2+c)*U - 4*X*U + X*U*V*(2-c)).
    Non-negative under the caller hypothesis
    4*X*U <= (2+c)*U + X*U*V*(2-c), which power relations
    discharge (X <= 1/2, or X = 1 with V >= 1, for 0 <= c <= 2). -/
theorem eacd_increment (c X Y U V : ℝ) :
    (betaEACD c X (Y / 2) U V - betaEACD c X Y U V)
        - (1 / 2) * c * Y * U * V * X
      = (Y / 2) * ((2 + c) * U - 4 * X * U + X * U * V * (2 - c)) := by
  unfold betaEACD
  ring

theorem eacd_increment_nonneg {c X Y U V : ℝ}
    (hY : 0 ≤ Y)
    (h : 4 * X * U ≤ (2 + c) * U + X * U * V * (2 - c)) :
    0 ≤ (betaEACD c X (Y / 2) U V - betaEACD c X Y U V)
        - (1 / 2) * c * Y * U * V * X := by
  rw [eacd_increment]
  have h2 : 0 ≤ (2 + c) * U - 4 * X * U + X * U * V * (2 - c) := by
    linarith
  exact mul_nonneg (by linarith) h2

/-- Discharge of the EACD caller hypothesis from power-value
    cases: 0 <= X <= 1/2 (sigma <= r-1) or X = 1 (sigma = r,
    V >= 1), for 0 <= c <= 2, U >= 0, V >= 0. The 0 <= X
    hypothesis is essential: X = 2^-(r-sigma) lies in (0,1];
    for unbounded X <= 0 the inequality is false (land1
    6731ad9b counterexample branch). -/
theorem eacd_hyp_of_cases {c X U V : ℝ}
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hXnn : 0 ≤ X)
    (hX : X ≤ 1 / 2 ∨ (X = 1 ∧ 1 ≤ V)) :
    4 * X * U ≤ (2 + c) * U + X * U * V * (2 - c) := by
  rcases hX with hX | ⟨rfl, hV1⟩
  · have hterm : 0 ≤ X * U * V * (2 - c) :=
      mul_nonneg (mul_nonneg (mul_nonneg hXnn hU) hV)
        (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hX hU,
      mul_nonneg hU hc0]
  · nlinarith [mul_nonneg hU (mul_nonneg
      (show (0:ℝ) ≤ V - 1 by linarith)
      (show (0:ℝ) ≤ 2 - c by linarith))]

end CollatzConjecture.QBWInclusionStage1
