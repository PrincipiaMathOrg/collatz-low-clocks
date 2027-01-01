import Mathlib.Tactic

namespace CollatzConjecture.EcdaPartnerAlgebra

/-- Abstract ECDA quantities from the part statement.  Here `A = c + 2`,
`p = X * U`, and `z = Y * V` are substituted inline.  The identification of
these quantities with any sequence/order data is a caller hypothesis and is
not asserted here. -/
noncomputable def E1 (c X Y U : ℝ) : ℝ :=
  (1 - X) * (2 - c + U * (2 * c - Y * (c + 2)))

noncomputable def DE (c X Y U V : ℝ) : ℝ :=
  (c + 2) * (1 - Y) - X * (2 - c) - 2 * c * X * U
    + X * Y * ((c + 2) * V * (U - 1) - (2 - c) * U + 4)

noncomputable def ME (c X Y U V t : ℝ) : ℝ :=
  2 * c * U * V + 4 - X * (2 - c) - 2 * c * (X * U) - (c + 2) * V * t
    + X * Y * U * (2 - c) * (V - 1)

noncomputable def F (c X Y V : ℝ) : ℝ :=
  (c + 2) * (1 - Y - X * (Y * V)) - X * (2 - c) + 4 * X * Y

noncomputable def B (c Y V : ℝ) : ℝ :=
  (c + 2) * (Y * V) - Y * (2 - c) - 2 * c

/-- (1) The partner identity `DE = F + p * B` with `p = X * U` holds
identically, with no hypotheses. -/
theorem de_eq_f_add_p_mul_b (c X Y U V : ℝ) :
    DE c X Y U V = F c X Y V + (X * U) * B c Y V := by
  unfold DE F B
  ring

/-- (2) The ME threshold: under the stated abstract hypotheses, if
`c > 0` and `q ≥ (c + 2) / (2 * c)` then `ME ≥ 0`. -/
theorem me_nonneg_of_threshold
    {c X Y U V t q : ℝ}
    (hc0 : 0 ≤ c) (hc23 : c ≤ 2 / 3)
    (hX0 : 0 < X) (hX12 : X ≤ 1 / 2)
    (hY0 : 0 < Y) (hY12 : Y ≤ 1 / 2)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (ht : 3 / 2 ≤ t)
    (hqp : X * U ≤ q)
    (hUV : U * V = V * t * q)
    (hcpos : 0 < c)
    (hq : (c + 2) / (2 * c) ≤ q) :
    0 ≤ ME c X Y U V t := by
  have hA : c + 2 ≤ 2 * c * q := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * c)] at hq
    linarith
  have hcq : (c + 2) / 2 ≤ c * q := by linarith
  have hVt : (3:ℝ) / 2 ≤ V * t := by
    calc (3:ℝ) / 2 = 1 * (3 / 2) := by ring
      _ ≤ V * t := by
          apply mul_le_mul hV ht (by norm_num) (by linarith)
  have hterm : 0 ≤ (V * t - 3 / 2) * (2 * c * q - (c + 2)) :=
    mul_nonneg (by linarith) (by linarith)
  have hXY : 0 ≤ X * Y * U * (2 - c) * (V - 1) := by
    apply mul_nonneg _ (by linarith : (0:ℝ) ≤ V - 1)
    apply mul_nonneg _ (by linarith : (0:ℝ) ≤ 2 - c)
    positivity
  have hXc : 0 ≤ (2 - c) * (1 - X) :=
    mul_nonneg (by linarith) (by linarith)
  have h2cXU : 2 * c * (X * U) ≤ 2 * c * q := by
    apply mul_le_mul_of_nonneg_left hqp (by linarith)
  have heq : 2 * c * U * V = 2 * c * (V * t * q) := by
    have := congrArg (fun w => 2 * c * w) hUV
    linarith [this]
  unfold ME
  nlinarith [hterm, hXY, hXc, h2cXU, hcq, heq]

/-- (3) The `s = 0, a = 1, delta = 1` specialization
`X = Y = 1 / 2, V = 1, t = 3 / 2` gives `ME = c * (U - 1)`. -/
theorem me_specialization (c U : ℝ) :
    ME c (1 / 2) (1 / 2) U 1 (3 / 2) = c * (U - 1) := by
  unfold ME
  ring

/-- Corollary of the specialization: in that case `ME ≥ 0` whenever
`c ≥ 0` and `U ≥ 1`. -/
theorem me_specialization_nonneg {c U : ℝ} (hc : 0 ≤ c) (hU : 1 ≤ U) :
    0 ≤ ME c (1 / 2) (1 / 2) U 1 (3 / 2) := by
  rw [me_specialization]
  exact mul_nonneg hc (by linarith)

end CollatzConjecture.EcdaPartnerAlgebra
