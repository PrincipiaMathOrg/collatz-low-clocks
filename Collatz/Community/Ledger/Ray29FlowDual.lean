import Mathlib

/-
Ray29 flow dual lower bound (abstract weak duality) for the part
"Ray29 flow dual lower bound" (lean-557667909188).

Goal text: "Formalize flow relaxation dual certificate >=47.  Why:
Ray29 Q toward noDivergentOrbit/noNontrivialCycle Row314 callbacks."

Honest scope: the concrete Ray29 network, costs, demands and dual
potentials are not attached to this part.  This file formalizes the
weak-duality step the certificate relies on: for a flow relaxation
`min ∑ c_e f_e` subject to `∑_e a_{i,e} f_e ≥ d_i`, `f_e ≥ 0`, any
dual-feasible potentials `y_i ≥ 0` with `∑_i y_i a_{i,e} ≤ c_e`
give `∑_i y_i d_i ≤ ∑_e c_e f_e` for every primal-feasible `f`; in
particular a certificate of value `≥ 47` lower-bounds the primal
optimum by 47.  Identification with Ray29 remains unproved; no
callback is discharged.
-/

namespace CollatzConjecture.Ray29FlowDual

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Weak duality for the flow relaxation. -/
theorem weak_duality
    (a : ι → κ → ℝ) (c : κ → ℝ) (d : ι → ℝ)
    (f : κ → ℝ) (y : ι → ℝ)
    (hf : ∀ e, 0 ≤ f e) (hy : ∀ i, 0 ≤ y i)
    (hprimal : ∀ i, d i ≤ ∑ e, a i e * f e)
    (hdual : ∀ e, ∑ i, y i * a i e ≤ c e) :
    ∑ i, y i * d i ≤ ∑ e, c e * f e := by
  have step1 : ∑ i, y i * d i ≤ ∑ i, y i * ∑ e, a i e * f e := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hprimal i) (hy i)
  have step2 : ∑ i, y i * ∑ e, a i e * f e
      = ∑ e, (∑ i, y i * a i e) * f e := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have step3 : ∑ e, (∑ i, y i * a i e) * f e
      ≤ ∑ e, c e * f e := by
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_right (hdual e) (hf e)
  linarith [step1, step2 ▸ step3]

/-- Certificate form: dual value at least 47 lower-bounds every
primal-feasible flow cost by 47. -/
theorem primal_ge_47_of_dual_certificate
    (a : ι → κ → ℝ) (c : κ → ℝ) (d : ι → ℝ)
    (f : κ → ℝ) (y : ι → ℝ)
    (hf : ∀ e, 0 ≤ f e) (hy : ∀ i, 0 ≤ y i)
    (hprimal : ∀ i, d i ≤ ∑ e, a i e * f e)
    (hdual : ∀ e, ∑ i, y i * a i e ≤ c e)
    (hcert : 47 ≤ ∑ i, y i * d i) :
    47 ≤ ∑ e, c e * f e :=
  le_trans hcert (weak_duality a c d f y hf hy hprimal hdual)

/-- No primal-feasible flow beats the certificate bound: cost
`< 47` is impossible under a `≥ 47` dual certificate. -/
theorem no_primal_below_47
    (a : ι → κ → ℝ) (c : κ → ℝ) (d : ι → ℝ)
    (f : κ → ℝ) (y : ι → ℝ)
    (hf : ∀ e, 0 ≤ f e) (hy : ∀ i, 0 ≤ y i)
    (hprimal : ∀ i, d i ≤ ∑ e, a i e * f e)
    (hdual : ∀ e, ∑ i, y i * a i e ≤ c e)
    (hcert : 47 ≤ ∑ i, y i * d i) :
    ¬ ∑ e, c e * f e < 47 :=
  not_lt.mpr
    (primal_ge_47_of_dual_certificate a c d f y hf hy hprimal hdual
      hcert)

/-- Scaling: a certificate of value `v > 0` rescales to value 47,
preserving dual feasibility up to the same cost scaling. -/
theorem dual_certificate_scale
    (a : ι → κ → ℝ) (c : κ → ℝ) (d : ι → ℝ) (y : ι → ℝ)
    {v : ℝ} (hv : 0 < v) (hval : ∑ i, y i * d i = v)
    (hdual : ∀ e, ∑ i, y i * a i e ≤ c e) :
    ∑ i, (47 / v * y i) * d i = 47 ∧
      ∀ e, ∑ i, (47 / v * y i) * a i e ≤ 47 / v * c e := by
  constructor
  · have : ∑ i, (47 / v * y i) * d i
        = 47 / v * ∑ i, y i * d i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [this, hval]
    field_simp
  · intro e
    have hnonneg : (0 : ℝ) ≤ 47 / v := by positivity
    have hsum : ∑ i, (47 / v * y i) * a i e
        = 47 / v * ∑ i, y i * a i e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (hdual e) hnonneg

end CollatzConjecture.Ray29FlowDual
