import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

namespace CollatzConjecture.FrontierURatiosEmber10

/-- The tilt parameter `λ = log (p / (1 - p))`. -/
noncomputable def tiltLam (p : ℝ) : ℝ := Real.log (p / (1 - p))

/-- The tilt factor `q = 2 * sqrt (p * (1 - p))`. -/
noncomputable def tiltQ (p : ℝ) : ℝ := 2 * Real.sqrt (p * (1 - p))

/-- The pair-tilt potential `U = m * exp (-λ |g| / 2) * q ^ D`. -/
noncomputable def tiltU (p m : ℝ) (g : ℤ) (D : ℕ) : ℝ :=
  m * Real.exp (-(tiltLam p) * |(g : ℝ)| / 2) * (tiltQ p) ^ D

lemma tiltQ_mul_exp_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    tiltQ p * Real.exp (tiltLam p / 2) = 2 * p := by
  have h1p : (0 : ℝ) < 1 - p := by linarith
  have hdiv : (0 : ℝ) < p / (1 - p) := by positivity
  have hexp : Real.exp (tiltLam p / 2) = Real.sqrt (p / (1 - p)) := by
    have hsq : (Real.exp (tiltLam p / 2)) ^ 2 = p / (1 - p) := by
      have h : (Real.exp (tiltLam p / 2)) ^ 2 = Real.exp (tiltLam p) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      rw [h, tiltLam, Real.exp_log hdiv]
    have hsqrt : Real.sqrt ((Real.exp (tiltLam p / 2)) ^ 2) = Real.exp (tiltLam p / 2) :=
      Real.sqrt_sq (le_of_lt (Real.exp_pos _))
    rw [hsq] at hsqrt
    exact hsqrt.symm
  have hst : Real.sqrt (p * (1 - p)) * Real.sqrt (p / (1 - p)) = p := by
    have hmul : p * (1 - p) * (p / (1 - p)) = p ^ 2 := by field_simp
    have h := Real.sqrt_mul (show (0 : ℝ) ≤ p * (1 - p) by positivity) (p / (1 - p))
    rw [hmul, Real.sqrt_sq hp0.le] at h
    exact h.symm
  unfold tiltQ
  rw [hexp]
  have : 2 * Real.sqrt (p * (1 - p)) * Real.sqrt (p / (1 - p))
      = 2 * (Real.sqrt (p * (1 - p)) * Real.sqrt (p / (1 - p))) := by ring
  rw [this, hst]

lemma tiltQ_mul_exp_neg_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    tiltQ p * Real.exp (-(tiltLam p) / 2) = 2 * (1 - p) := by
  have h1p : (0 : ℝ) < 1 - p := by linarith
  have hdiv : (0 : ℝ) < p / (1 - p) := by positivity
  have hexp : Real.exp (-(tiltLam p) / 2) = (Real.sqrt (p / (1 - p)))⁻¹ := by
    have hpos : Real.exp (tiltLam p / 2) = Real.sqrt (p / (1 - p)) := by
      have hsq : (Real.exp (tiltLam p / 2)) ^ 2 = p / (1 - p) := by
        have h : (Real.exp (tiltLam p / 2)) ^ 2 = Real.exp (tiltLam p) := by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring
        rw [h, tiltLam, Real.exp_log hdiv]
      have hsqrt : Real.sqrt ((Real.exp (tiltLam p / 2)) ^ 2) = Real.exp (tiltLam p / 2) :=
        Real.sqrt_sq (le_of_lt (Real.exp_pos _))
      rw [hsq] at hsqrt
      exact hsqrt.symm
    have hneg : Real.exp (-(tiltLam p) / 2) = (Real.exp (tiltLam p / 2))⁻¹ := by
      rw [show -(tiltLam p) / 2 = -(tiltLam p / 2) by ring, Real.exp_neg]
    rw [hneg, hpos]
  have hst : Real.sqrt (p * (1 - p)) / Real.sqrt (p / (1 - p)) = 1 - p := by
    have hsq : (Real.sqrt (p * (1 - p)) / Real.sqrt (p / (1 - p))) ^ 2 = (1 - p) ^ 2 := by
      have h1pn : (1 - p) ≠ 0 := ne_of_gt h1p
      have hp0n : p ≠ 0 := ne_of_gt hp0
      rw [div_pow, Real.sq_sqrt (mul_nonneg hp0.le (by linarith : (0 : ℝ) ≤ 1 - p)),
        Real.sq_sqrt hdiv.le]
      field_simp
    have hnonneg : (0 : ℝ) ≤ Real.sqrt (p * (1 - p)) / Real.sqrt (p / (1 - p)) := by
      apply div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · have h2 : Real.sqrt (p * (1 - p)) / Real.sqrt (p / (1 - p)) = 0 := by linarith
      have h3 : (1 - p) = 0 := by linarith
      linarith
  have hC : Real.sqrt (p / (1 - p)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos hdiv)
  have h4 : Real.sqrt (p * (1 - p)) = (1 - p) * Real.sqrt (p / (1 - p)) := by
    have h5 := congrArg (fun x => x * Real.sqrt (p / (1 - p))) hst
    rwa [div_mul_cancel₀ _ hC] at h5
  unfold tiltQ
  rw [hexp, h4]
  calc 2 * ((1 - p) * Real.sqrt (p / (1 - p))) * (Real.sqrt (p / (1 - p)))⁻¹
      = 2 * (1 - p) * (Real.sqrt (p / (1 - p)) * (Real.sqrt (p / (1 - p)))⁻¹) := by ring
    _ = 2 * (1 - p) := by rw [mul_inv_cancel₀ hC]; ring

lemma tiltU_pos {p m : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : 0 < m) (g : ℤ) (D : ℕ) :
    0 < tiltU p m g D := by
  unfold tiltU tiltQ
  have hprod : (0 : ℝ) < p * (1 - p) := mul_pos hp0 (by linarith)
  have hq : (0 : ℝ) < 2 * Real.sqrt (p * (1 - p)) :=
    mul_pos (by norm_num) (Real.sqrt_pos_of_pos hprod)
  exact mul_pos (mul_pos hm (Real.exp_pos _)) (pow_pos hq D)

/-- Equal-node one-step ratio: expectation is exactly `U`. -/
lemma equal_ratio (p m : ℝ) (g : ℤ) (D : ℕ) :
    p * tiltU p (m + (1 - p)) g D + (1 - p) * tiltU p (m - p) g D
      = tiltU p m g D := by
  unfold tiltU
  ring

/-- Differ-node ratio at `g ≥ 1`: exactly `U`. -/
lemma differ_ratio_of_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℝ) {g : ℤ} (hg : 1 ≤ g)
    (D : ℕ) :
    (tiltU p (m + (1 - p)) (g - 1) (D + 1) + tiltU p (m - p) (g + 1) (D + 1)) / 2
      = tiltU p m g D := by
  have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have habs1 : |((g - 1 : ℤ) : ℝ)| = |(g : ℝ)| - 1 := by
    have h1 : ((g - 1 : ℤ) : ℝ) = (g : ℝ) - 1 := by push_cast; ring
    rw [h1, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (g : ℝ) - 1),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (g : ℝ))]
  have habs2 : |((g + 1 : ℤ) : ℝ)| = |(g : ℝ)| + 1 := by
    have h1 : ((g + 1 : ℤ) : ℝ) = (g : ℝ) + 1 := by push_cast; ring
    rw [h1, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (g : ℝ) + 1),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (g : ℝ))]
  have h1 := tiltQ_mul_exp_half hp0 hp1
  have h2 := tiltQ_mul_exp_neg_half hp0 hp1
  unfold tiltU
  rw [habs1, habs2, pow_succ]
  have e1 : -(tiltLam p) * (|(g : ℝ)| - 1) / 2
      = -(tiltLam p) * |(g : ℝ)| / 2 + tiltLam p / 2 := by ring
  have e2 : -(tiltLam p) * (|(g : ℝ)| + 1) / 2
      = -(tiltLam p) * |(g : ℝ)| / 2 + (-(tiltLam p) / 2) := by ring
  rw [e1, e2, Real.exp_add, Real.exp_add]
  have key : ((m + (1 - p)) * (Real.exp (-(tiltLam p) * |(g : ℝ)| / 2) * Real.exp (tiltLam p / 2))
        * (tiltQ p ^ D * tiltQ p)
      + (m - p) * (Real.exp (-(tiltLam p) * |(g : ℝ)| / 2) * Real.exp (-(tiltLam p) / 2))
        * (tiltQ p ^ D * tiltQ p)) / 2
      = tiltU p m g D := by
    unfold tiltU
    have : ((m + (1 - p)) * (Real.exp (-(tiltLam p) * |(g : ℝ)| / 2) * Real.exp (tiltLam p / 2))
          * (tiltQ p ^ D * tiltQ p)
        + (m - p) * (Real.exp (-(tiltLam p) * |(g : ℝ)| / 2) * Real.exp (-(tiltLam p) / 2))
          * (tiltQ p ^ D * tiltQ p)) / 2
        = (Real.exp (-(tiltLam p) * |(g : ℝ)| / 2) * tiltQ p ^ D) / 2
          * ((m + (1 - p)) * (tiltQ p * Real.exp (tiltLam p / 2))
            + (m - p) * (tiltQ p * Real.exp (-(tiltLam p) / 2))) := by ring
    rw [this, h1, h2]
    ring
  exact key

/-- Differ-node ratio at `g ≤ -1`: exactly `(1 - (2p - 1) / m) * U`. -/
lemma differ_ratio_of_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m : ℝ} (hm : m ≠ 0)
    {g : ℤ} (hg : g ≤ -1) (D : ℕ) :
    (tiltU p (m + (1 - p)) (g - 1) (D + 1) + tiltU p (m - p) (g + 1) (D + 1)) / 2
      = (1 - (2 * p - 1) / m) * tiltU p m g D := by
  have hgR : (g : ℝ) ≤ -1 := by exact_mod_cast hg
  have habs1 : |((g - 1 : ℤ) : ℝ)| = |(g : ℝ)| + 1 := by
    have h1 : ((g - 1 : ℤ) : ℝ) = (g : ℝ) - 1 := by push_cast; ring
    rw [h1, abs_of_nonpos (by linarith : (g : ℝ) - 1 ≤ 0),
      abs_of_nonpos (by linarith : (g : ℝ) ≤ 0)]
    ring
  have habs2 : |((g + 1 : ℤ) : ℝ)| = |(g : ℝ)| - 1 := by
    have h1 : ((g + 1 : ℤ) : ℝ) = (g : ℝ) + 1 := by push_cast; ring
    have h2 : (g : ℝ) + 1 ≤ 0 := by linarith
    rw [h1, abs_of_nonpos h2, abs_of_nonpos (by linarith : (g : ℝ) ≤ 0)]
    ring
  have h1 := tiltQ_mul_exp_half hp0 hp1
  have h2 := tiltQ_mul_exp_neg_half hp0 hp1
  unfold tiltU
  rw [habs1, habs2, pow_succ]
  have e1 : -(tiltLam p) * (|(g : ℝ)| + 1) / 2
      = -(tiltLam p) * |(g : ℝ)| / 2 + (-(tiltLam p) / 2) := by ring
  have e2 : -(tiltLam p) * (|(g : ℝ)| - 1) / 2
      = -(tiltLam p) * |(g : ℝ)| / 2 + tiltLam p / 2 := by ring
  rw [e1, e2, Real.exp_add, Real.exp_add]
  have factored : ((m + (1 - p)) * (Real.exp (-(tiltLam p) * |(g : ℝ)| / 2) * Real.exp (-(tiltLam p) / 2))
        * (tiltQ p ^ D * tiltQ p)
      + (m - p) * (Real.exp (-(tiltLam p) * |(g : ℝ)| / 2) * Real.exp (tiltLam p / 2))
        * (tiltQ p ^ D * tiltQ p)) / 2
      = (Real.exp (-(tiltLam p) * |(g : ℝ)| / 2) * tiltQ p ^ D) / 2
        * ((m + (1 - p)) * (tiltQ p * Real.exp (-(tiltLam p) / 2))
          + (m - p) * (tiltQ p * Real.exp (tiltLam p / 2))) := by ring
  rw [factored, h1, h2]
  field_simp
  ring

/-- Conditional block factor at `g ≤ -1` when `0 < m ≤ M` and `p > 1/2`:
the differ expectation is at most `(1 - (2p - 1) / M) * U`. -/
lemma differ_factor_le_of_m_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp2 : (1 : ℝ) / 2 < p)
    {m M : ℝ} (hm0 : 0 < m) (hmM : m ≤ M) (hM : 0 < M) {g : ℤ} (hg : g ≤ -1) (D : ℕ) :
    (tiltU p (m + (1 - p)) (g - 1) (D + 1) + tiltU p (m - p) (g + 1) (D + 1)) / 2
      ≤ (1 - (2 * p - 1) / M) * tiltU p m g D := by
  rw [differ_ratio_of_neg hp0 hp1 (ne_of_gt hm0) hg D]
  have hU : (0 : ℝ) ≤ tiltU p m g D := le_of_lt (tiltU_pos hp0 hp1 hm0 g D)
  have hdiv : (2 * p - 1) / M ≤ (2 * p - 1) / m := by
    rw [div_le_div_iff₀ hM hm0]
    exact mul_le_mul_of_nonneg_left hmM (by linarith : (0 : ℝ) ≤ 2 * p - 1)
  have hfac : (1 : ℝ) - (2 * p - 1) / m ≤ 1 - (2 * p - 1) / M := by linarith
  exact mul_le_mul_of_nonneg_right hfac hU

/-- Differ-node ratio at `g = 0`: exactly `(1 - p) * (2m + 1 - 2p) / m * U`. -/
lemma differ_ratio_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m : ℝ} (hm : m ≠ 0) (D : ℕ) :
    (tiltU p (m + (1 - p)) (-1) (D + 1) + tiltU p (m - p) 1 (D + 1)) / 2
      = ((1 - p) * (2 * m + 1 - 2 * p) / m) * tiltU p m 0 D := by
  have h2 := tiltQ_mul_exp_neg_half hp0 hp1
  unfold tiltU
  have habs1 : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
  have habs2 : |((1 : ℤ) : ℝ)| = 1 := by norm_num
  have habs0 : |((0 : ℤ) : ℝ)| = 0 := by norm_num
  rw [habs1, habs2, habs0, pow_succ]
  simp only [mul_zero, zero_div, Real.exp_zero]
  have factored : ((m + (1 - p)) * Real.exp (-(tiltLam p) * 1 / 2) * (tiltQ p ^ D * tiltQ p)
      + (m - p) * Real.exp (-(tiltLam p) * 1 / 2) * (tiltQ p ^ D * tiltQ p)) / 2
      = (tiltQ p ^ D) / 2 * ((m + (1 - p)) + (m - p)) * (tiltQ p * Real.exp (-(tiltLam p) / 2)) := by
    have e : -(tiltLam p) * 1 / 2 = -(tiltLam p) / 2 := by ring
    rw [e]
    ring
  rw [factored, h2]
  field_simp
  ring

/-- `1 / 2 < log 2 / log 3`. -/
lemma half_lt_logB32 : (1 : ℝ) / 2 < Real.log 2 / Real.log 3 := by
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ h3]
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h44 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h44, Real.log_pow]
    norm_num
  have hlt : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [h4] at hlt
  linarith

/-- `log 2 / log 3 < 1`. -/
lemma logB32_lt_one : Real.log 2 / Real.log 3 < 1 := by
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  rw [div_lt_one h3]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end CollatzConjecture.FrontierURatiosEmber10
