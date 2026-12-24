import Mathlib

/-!
[lean-b] Stage2 of lean-785d1ef3a00b (stage1 landed 66b0efcd). Order values exactly as
audit/verify_thinking_k_run47_delta_neg2.py vals() in abstract
variables X=2^-a, Y=2^-j, U=(3/2)^d, V=(3/2)^s (partner t=m+i
analogously).  Identification with beta order values is a caller
hypothesis, NOT established.
-/

namespace CollatzConjecture.UniformDeltaNegIdentities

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
theorem cdea_closed (c X Y U V : ℝ) :
    cdeaVal c X Y U V
      = X * (c * (U * V) * (2 - Y) - (c + 2) * V + 4) - 2 := by
  unfold cdeaVal; ring

/-- DEAC(s) gap identity (run49). -/
theorem deac_gap (c X Y U V : ℝ) :
    deacVal c X Y U V - cdeaVal c X Y U V
      = (1 - Y) * ((c + 2) * (1 + V * X) - 2 * X * (2 + c * (U * V))) := by
  unfold deacVal cdeaVal; ring

/-- ACDE closed form in W=U*V. -/
theorem acde_closed (c X Y U V : ℝ) :
    acdeVal c X Y U V
      = (U * V) * (2 * c - c * Y - 2 * Y + 2 * X * Y)
        - (c + 2) * V + 2 := by
  unfold acdeVal; ring

/-- Partner ACDE(t) gap, abstract: t-variables Xt Yt Ut Vt with
    Ut*Vt = U*V (=W) and Vt = V*rho supplied by caller
    (rho=(2/3)^(j-i) at t=m+i in the consumer). -/
theorem acde_partner_gap {c X Y U V Xt Yt Ut Vt rho : ℝ}
    (hW : Ut * Vt = U * V) (hVt : Vt = V * rho) :
    acdeVal c Xt Yt Ut Vt - cdeaVal c X Y U V
      = (U * V) * (2 * c - c * Yt - 2 * Yt + 2 * Xt * Yt)
        - (c + 2) * (V * rho) + 2
        - (X * (c * (U * V) * (2 - Y) - (c + 2) * V + 4) - 2) := by
  rw [acde_closed, cdea_closed, hW, hVt]

/-- EACD closed form (sympy expand verified 2026-12-19 lean-b). -/
theorem eacd_closed (c X Y U V : ℝ) :
    eacdVal c X Y U V
      = -2 * U * V * X * Y + 4 * U * X * Y - U * Y * c
        - 2 * U * Y + 2 * U * c - c := by
  unfold eacdVal; ring

/-- DEAC closed form (sympy expand verified 2026-12-19 lean-b). -/
theorem deac_closed (c X Y U V : ℝ) :
    deacVal c X Y U V
      = U * V * X * Y * c - V * X * Y * c - 2 * V * X * Y
        + 4 * X * Y - Y * c - 2 * Y + c := by
  unfold deacVal; ring

end CollatzConjecture.UniformDeltaNegIdentities
