import Mathlib

/- ECDA diff identification, algebraic stage (lean-9e47f97d88b8).
Abstract exact algebra only. Closed-form order expressions from
n-e826857c3b (X = 2^-a, Y = 2^-g, U = (3/2)^d, V = (3/2)^e,
T = XYUV, A = c+2):
  DEAC = cT - (c+2)XYV + 4XY - (c+2)Y + c
  EACD = -2T + 4UXY - (c+2)UY + 2cU - c
  ECDA = -2T + (2-c)UXY + 2cUX + (2-c)X - 2
This file proves by ring that EACD - ECDA equals the E1 expression
(1-X)(2-c+U(2c-Y(c+2))) of n-9fc4bca807/n-48dfd4bad1 (I3), and
DEAC - ECDA equals the D_E expression
(c+2)(1-Y) - X(2-c) - 2cXU + XY[(c+2)V(U-1) - (2-c)U + 4]
of n-9fc4bca807, for all real c X Y U V (no hypotheses needed).
NOT established: that these closed forms equal the beta_k block-order
values (sequence identification), ECDA elimination assembly, Q(B),
persistence. -/

namespace EcdaIdentification

noncomputable def deac (c X Y U V : ℝ) : ℝ :=
  c * (X * Y * U * V) - (c + 2) * X * Y * V + 4 * X * Y
    - (c + 2) * Y + c

noncomputable def eacd (c X Y U V : ℝ) : ℝ :=
  -2 * (X * Y * U * V) + 4 * U * X * Y - (c + 2) * U * Y
    + 2 * c * U - c

noncomputable def ecda (c X Y U V : ℝ) : ℝ :=
  -2 * (X * Y * U * V) + (2 - c) * U * X * Y + 2 * c * U * X
    + (2 - c) * X - 2

theorem eacd_sub_ecda (c X Y U V : ℝ) :
    eacd c X Y U V - ecda c X Y U V
      = (1 - X) * (2 - c + U * (2 * c - Y * (c + 2))) := by
  simp only [eacd, ecda]
  ring

theorem deac_sub_ecda (c X Y U V : ℝ) :
    deac c X Y U V - ecda c X Y U V
      = (c + 2) * (1 - Y) - X * (2 - c) - 2 * c * X * U
        + X * Y * ((c + 2) * V * (U - 1) - (2 - c) * U + 4) := by
  simp only [deac, ecda]
  ring

end EcdaIdentification
