import Mathlib

namespace LogRatioTrenormEta

/-- Log-ratio trenorm eta for a factor interval `[b, a]`, `0 < b ≤ a`. -/
noncomputable def eta (a b : ℝ) : ℝ :=
  (Real.sqrt a - Real.sqrt b) / (Real.sqrt a + Real.sqrt b)

theorem eta_nonneg {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) : 0 ≤ eta a b := by
  unfold eta
  apply div_nonneg
  · have h : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hba
    linarith
  · have h1 : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    have h2 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
    linarith

theorem eta_lt_one {a b : ℝ} (hb : 0 < b) : eta a b < 1 := by
  unfold eta
  have h1 : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have h2 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  rw [div_lt_one (by linarith : (0:ℝ) < Real.sqrt a + Real.sqrt b)]
  linarith

/-- Derivative-free form recorded in the part: with `r = a / b`,
`eta * (1 + sqrt r) = sqrt r - 1`. -/
theorem eta_mul_one_add_sqrt_ratio {a b : ℝ} (hb : 0 < b) :
    eta a b * (1 + Real.sqrt (a / b)) = Real.sqrt (a / b) - 1 := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsqrt : Real.sqrt (a / b) = Real.sqrt a / Real.sqrt b :=
    Real.sqrt_div' a (le_of_lt hb)
  unfold eta
  rw [hsqrt]
  field_simp
  ring

/-- Key log inequality: `log (1+v) - log (1-v) ≥ 2v` for `0 ≤ v < 1`,
by derivative monotonicity (`f' = 2v²/(1-v²) ≥ 0`). -/
theorem two_mul_le_log_ratio {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    2 * v ≤ Real.log (1 + v) - Real.log (1 - v) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hdiff : DifferentiableOn ℝ f (Set.Ioo (-1) 1) := by
    intro x hx
    simp only [Set.mem_Ioo] at hx
    apply DifferentiableWithinAt.sub
    · apply DifferentiableWithinAt.sub
      · apply DifferentiableWithinAt.log
        · exact (DifferentiableWithinAt.add (differentiableWithinAt_const (1:ℝ)) differentiableWithinAt_id)
        · simp [show (1:ℝ) + x ≠ 0 by linarith]
      · apply DifferentiableWithinAt.log
        · exact (DifferentiableWithinAt.sub (differentiableWithinAt_const (1:ℝ)) differentiableWithinAt_id)
        · simp [show (1:ℝ) - x ≠ 0 by linarith]
    · exact DifferentiableWithinAt.mul (differentiableWithinAt_const (2:ℝ)) differentiableWithinAt_id
  have hmono : MonotoneOn f (Set.Icc 0 v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
    · exact hdiff.continuousOn.mono (by
        intro x hx
        simp only [Set.mem_Icc] at hx
        simp only [Set.mem_Ioo]
        constructor <;> linarith)
    · exact hdiff.mono (by
        intro x hx
        rw [interior_Icc] at hx
        simp only [Set.mem_Ioo] at hx ⊢
        constructor <;> linarith)
    · intro x hx
      rw [interior_Icc] at hx
      simp only [Set.mem_Ioo] at hx
      have h1 : (1:ℝ) + x ≠ 0 := by linarith
      have h2 : (1:ℝ) - x ≠ 0 := by linarith
      have hderiv : deriv f x = 1 / (1 + x) + 1 / (1 - x) - 2 := by
        have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
          have h := ((hasDerivAt_id x).const_add (1:ℝ)).log h1
          simpa [Function.comp_def] using h
        have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
          have h := ((hasDerivAt_id x).const_sub (1:ℝ)).log h2
          simpa [Function.comp_def] using h
        have hd3 : HasDerivAt (fun y : ℝ => (2:ℝ) * y) 2 x := by
          simpa using (hasDerivAt_id x).const_mul (2:ℝ)
        have h := ((hd1.sub hd2).sub hd3).deriv
        show deriv (fun y : ℝ => Real.log (1 + y) - Real.log (1 - y) - 2 * y) x = _
        rw [show (fun y : ℝ => Real.log (1 + y) - Real.log (1 - y) - 2 * y)
            = ((fun y : ℝ => Real.log (1 + y)) - (fun y : ℝ => Real.log (1 - y))
              - (fun y : ℝ => (2:ℝ) * y)) from rfl, h]
        ring
      rw [hderiv]
      have hpos : (0:ℝ) < (1 + x) * (1 - x) :=
        mul_pos (by linarith) (by linarith)
      rw [show (1:ℝ) / (1 + x) + 1 / (1 - x) - 2
          = 2 * x ^ 2 / ((1 + x) * (1 - x)) by field_simp; ring]
      positivity
  have h := hmono (Set.left_mem_Icc.mpr hv0) (Set.right_mem_Icc.mpr hv0) hv0
  simp only [f] at h
  simp at h
  linarith

/-- (1) `eta a b ≤ log (a / b) / 4` for `0 < b ≤ a` (equivalently
`eta = tanh (log (a/b) / 4) ≤ log (a/b) / 4`). -/
theorem eta_le_log_div_four {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    eta a b ≤ Real.log (a / b) / 4 := by
  set e := eta a b with he
  have he0 : 0 ≤ e := eta_nonneg hb hba
  have he1 : e < 1 := eta_lt_one hb
  have hkey := two_mul_le_log_ratio he0 he1
  -- (1+e)/(1-e) = sqrt a / sqrt b, so log((1+e)/(1-e)) = log(a/b)/2
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (lt_of_lt_of_le hb hba)
  have hratio : (1 + e) / (1 - e) = Real.sqrt a / Real.sqrt b := by
    rw [he]
    unfold eta
    field_simp [ne_of_gt hsb, ne_of_gt hsa,
      show Real.sqrt a + Real.sqrt b ≠ 0 by positivity] <;> ring
  have hlog : Real.log (1 + e) - Real.log (1 - e)
      = Real.log (a / b) / 2 := by
    have h1 : Real.log ((1 + e) / (1 - e))
        = Real.log (1 + e) - Real.log (1 - e) := by
      rw [Real.log_div (by linarith) (by linarith)]
    have h2 : Real.log (Real.sqrt a / Real.sqrt b)
        = Real.log (a / b) / 2 := by
      rw [← Real.sqrt_div' a (le_of_lt hb)]
      rw [Real.log_sqrt (div_nonneg (le_of_lt (lt_of_lt_of_le hb hba)) (le_of_lt hb))]
    rw [← h1, hratio, h2]
  rw [hlog] at hkey
  linarith

/-- (2) Per-row max form: if every row satisfies `rowL1 i ≤ 2 * eta_i`
(the trenorm row bound, as an explicit hypothesis) and every `eta_i ≤ M`
(the max, not an average), then every row satisfies `rowL1 i ≤ 2 * M`.
This is the form the `delta_q` perturbation consumer consumes. -/
theorem rowL1_le_two_mul_max {ι : Type*} (rowL1 etaRow : ι → ℝ) (M : ℝ)
    (hrow : ∀ i, rowL1 i ≤ 2 * etaRow i)
    (hmax : ∀ i, etaRow i ≤ M) :
    ∀ i, rowL1 i ≤ 2 * M := by
  intro i
  have h := hrow i
  have hm := hmax i
  linarith

/-- (3) Composition, exact form: factor intervals `[b₁,a₁]`, `[b₂,a₂]`
compose to `[b₁*b₂, a₁*a₂]` with
`eta_total = (eta₁ + eta₂) / (1 + eta₁ * eta₂)`. -/
theorem eta_mul {a₁ b₁ a₂ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hba₁ : b₁ ≤ a₁) (hba₂ : b₂ ≤ a₂) :
    eta (a₁ * a₂) (b₁ * b₂)
      = (eta a₁ b₁ + eta a₂ b₂) / (1 + eta a₁ b₁ * eta a₂ b₂) := by
  have ha₁ : 0 < a₁ := lt_of_lt_of_le hb₁ hba₁
  have ha₂ : 0 < a₂ := lt_of_lt_of_le hb₂ hba₂
  have hs1 : 0 < Real.sqrt b₁ := Real.sqrt_pos.mpr hb₁
  have hs2 : 0 < Real.sqrt b₂ := Real.sqrt_pos.mpr hb₂
  have hsa1 : 0 < Real.sqrt a₁ := Real.sqrt_pos.mpr ha₁
  have hsa2 : 0 < Real.sqrt a₂ := Real.sqrt_pos.mpr ha₂
  unfold eta
  rw [Real.sqrt_mul (le_of_lt ha₁) a₂, Real.sqrt_mul (le_of_lt hb₁) b₂]
  set X₁ := Real.sqrt a₁ with hX₁
  set Y₁ := Real.sqrt b₁ with hY₁
  set X₂ := Real.sqrt a₂ with hX₂
  set Y₂ := Real.sqrt b₂ with hY₂
  have hne1 : X₁ + Y₁ ≠ 0 := by positivity
  have hne2 : X₂ + Y₂ ≠ 0 := by positivity
  have hne3 : X₁ * X₂ + Y₁ * Y₂ ≠ 0 := by positivity
  have hne4 : X₁ * X₂ * 2 + Y₁ * Y₂ * 2 ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3, hne4]
  rw [eq_div_iff (by
    have h : (X₁ + Y₁) * (X₂ + Y₂) + (X₁ - Y₁) * (X₂ - Y₂)
        = 2 * (X₁ * X₂ + Y₁ * Y₂) := by ring
    rw [h]
    positivity)]
  ring

/-- (3, bound form) `eta_total ≤ eta₁ + eta₂`. -/
theorem eta_mul_le {a₁ b₁ a₂ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hba₁ : b₁ ≤ a₁) (hba₂ : b₂ ≤ a₂) :
    eta (a₁ * a₂) (b₁ * b₂) ≤ eta a₁ b₁ + eta a₂ b₂ := by
  rw [eta_mul hb₁ hb₂ hba₁ hba₂]
  have he1 : 0 ≤ eta a₁ b₁ := eta_nonneg hb₁ hba₁
  have he2 : 0 ≤ eta a₂ b₂ := eta_nonneg hb₂ hba₂
  apply div_le_self (by linarith)
  nlinarith [mul_nonneg he1 he2]

end LogRatioTrenormEta
