import Mathlib

/-! Tao, Lemma 7.2 with the sharp constant: `|cos πθ| ≤ exp(-π²θ²/2)`. -/
namespace CollatzConjecture.TaoCosine
open Real

/-- `cos x ≤ exp(-x²/2)` on `[0, π/2]`. -/
theorem cos_le_exp_neg_sq_half_of_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) :
    cos x ≤ exp (-(x ^ 2 / 2)) := by
  let k : ℝ → ℝ := fun y => cos y * exp (y ^ 2 / 2)
  have hcont : ContinuousOn k (Set.Icc 0 (π / 2)) := by fun_prop
  have hd : ∀ y, HasDerivAt k (exp (y ^ 2 / 2) * (y * cos y - sin y)) y := by
    intro y
    have h1 := (hasDerivAt_cos y)
    have h2 : HasDerivAt (fun y : ℝ => exp (y ^ 2 / 2)) (exp (y ^ 2 / 2) * y) y := by
      have := ((hasDerivAt_pow 2 y).div_const 2).exp
      convert this using 1; push_cast; ring
    convert h1.mul h2 using 1; ring
  have hanti : AntitoneOn k (Set.Icc 0 (π / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
    · intro y _; exact (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hd y).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      have hc : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], hy.2⟩
      have ht := le_tan hy.1.le hy.2
      rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
      linarith
  have := hanti ⟨le_refl 0, by linarith [pi_pos]⟩ ⟨h0, h1⟩ h0
  simp only [k, cos_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, exp_zero] at this
  have he := exp_pos (x ^ 2 / 2)
  calc cos x = cos x * exp (x ^ 2 / 2) * exp (-(x ^ 2 / 2)) := by
        rw [mul_assoc, ← exp_add]; simp
    _ ≤ 1 * exp (-(x ^ 2 / 2)) := mul_le_mul_of_nonneg_right this (exp_pos _).le
    _ = _ := one_mul _

/-- `|cos x| ≤ exp(-x²/2)` for `|x| ≤ π/2`. -/
theorem abs_cos_le_exp_neg_sq_half {x : ℝ} (hx : |x| ≤ π / 2) :
    |cos x| ≤ exp (-(x ^ 2 / 2)) := by
  have hc : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [neg_abs_le x])
    (by linarith [le_abs_self x])
  rw [abs_of_nonneg hc, ← cos_abs, ← sq_abs]
  exact cos_le_exp_neg_sq_half_of_nonneg (abs_nonneg x) hx

/-- `|(1 + e^{-2πiθ})/2| = |cos πθ|`. -/
theorem norm_half_one_add_exp (θ : ℝ) :
    ‖(1 + Complex.exp (-(2 * π * θ : ℝ) * Complex.I)) / 2‖ = |cos (π * θ)| := by
  have h : (1 + Complex.exp (-(2 * π * θ : ℝ) * Complex.I)) / 2 =
      Complex.exp (-(π * θ : ℝ) * Complex.I) * (Complex.cos (π * θ : ℝ)) := by
    rw [Complex.cos, mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add,
      show -((π * θ : ℝ) : ℂ) * Complex.I + ((π * θ : ℝ) : ℂ) * Complex.I = 0 by ring,
      show -((π * θ : ℝ) : ℂ) * Complex.I + -((π * θ : ℝ) : ℂ) * Complex.I =
        -((2 * π * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_zero]
  rw [h, norm_mul, Complex.norm_exp]
  rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
  simp

/-- **Tao, Lemma 7.2, sharp form.** For `ε < |θ| ≤ 1/2`,
`|(1 + e^{-2πiθ})/2| ≤ exp(-π²ε²/2)` (Tao states `exp(-ε³)`). -/
theorem white_cancel {θ ε : ℝ} (hθ : |θ| ≤ 1 / 2) (hε : 0 ≤ ε) (hw : ε < |θ|) :
    ‖(1 + Complex.exp (-(2 * π * θ : ℝ) * Complex.I)) / 2‖ ≤ exp (-(π ^ 2 * ε ^ 2 / 2)) := by
  rw [norm_half_one_add_exp]
  have hx : |π * θ| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos]; nlinarith [pi_pos]
  refine (abs_cos_le_exp_neg_sq_half hx).trans (exp_le_exp.mpr ?_)
  have : ε ^ 2 ≤ θ ^ 2 := by rw [← sq_abs θ]; nlinarith
  nlinarith [pi_pos, sq_nonneg π]

/-- Tao's literal form: `exp(-ε³)` follows for `0 ≤ ε ≤ 1`. -/
theorem white_cancel_tao {θ ε : ℝ} (hθ : |θ| ≤ 1 / 2) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : ε < |θ|) :
    ‖(1 + Complex.exp (-(2 * π * θ : ℝ) * Complex.I)) / 2‖ ≤ exp (-ε ^ 3) := by
  refine (white_cancel hθ hε hw).trans (exp_le_exp.mpr ?_)
  have hp : (3:ℝ) < π := pi_gt_three
  have : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  have h9 : 9 ≤ π ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right h9 (sq_nonneg ε)
  linarith [sq_nonneg ε]

/-! ### The character `χ` on `ZMod M` and Tao's `f(x,3)` -/

/-- `e_M(z) = exp(-2πi z/M)` for `z : ZMod M`. -/
noncomputable def eM {M : ℕ} (z : ZMod M) : ℂ :=
  Complex.exp (-(2 * π * ((z.val : ℝ) / M) : ℝ) * Complex.I)

/-- Signed fractional part `z/M` in `[-1/2, 1/2]`. -/
noncomputable def sfr {M : ℕ} (z : ZMod M) : ℝ := (z.val : ℝ) / M - round ((z.val : ℝ) / M)

lemma sfr_abs {M : ℕ} (z : ZMod M) : |sfr z| ≤ 1 / 2 := abs_sub_round _

lemma exp_shift (x : ℝ) (k : ℤ) :
    Complex.exp (-(2 * π * (x + k) : ℝ) * Complex.I) =
      Complex.exp (-(2 * π * x : ℝ) * Complex.I) := by
  have : (-(2 * π * (x + k) : ℝ) : ℂ) * Complex.I =
      -(2 * π * x : ℝ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma eM_sfr {M : ℕ} (z : ZMod M) :
    eM z = Complex.exp (-(2 * π * sfr z : ℝ) * Complex.I) := by
  unfold eM sfr
  rw [← exp_shift _ (-round ((z.val : ℝ) / M))]; push_cast; ring_nf

lemma eM_add {M : ℕ} [NeZero M] (z w : ZMod M) : eM (z + w) = eM z * eM w := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hd : (M : ℤ) ∣ ((z + w).val : ℤ) - (z.val + w.val) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  obtain ⟨q, hq⟩ := hd
  have hr : ((z + w).val : ℝ) / M = ((z.val : ℝ) / M + (w.val : ℝ) / M) + q := by
    have : ((z + w).val : ℝ) = z.val + w.val + M * q := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hq; push_cast at this; linarith
    rw [this]; field_simp
  unfold eM; rw [hr, exp_shift, ← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_eM {M : ℕ} (z : ZMod M) : ‖eM z‖ = 1 := by
  unfold eM; rw [Complex.norm_exp]; simp

/-- Tao's `f(x,3) = (χ(5x) + χ(7x))/2` with `χ(y) = e_M(ξ y)`, (7.4) at `b = 3`. -/
noncomputable def f3 {M : ℕ} (ξ x : ZMod M) : ℂ := (eM (ξ * (5 * x)) + eM (ξ * (7 * x))) / 2

/-- **Tao, Lemma 7.2 (sharp).** `|f(x,3)| = |cos(π θ)|` with `θ = {ξ·2x/M}`, hence
`|f(x,3)| ≤ exp(-π²ε²/2)` whenever `|θ| > ε` (the point is white). -/
theorem f3_norm {M : ℕ} [NeZero M] (ξ x : ZMod M) :
    ‖f3 ξ x‖ = |cos (π * sfr (ξ * (2 * x)))| := by
  have h7 : ξ * (7 * x) = ξ * (5 * x) + ξ * (2 * x) := by ring
  unfold f3; rw [h7, eM_add, ← mul_one_add, mul_div_assoc, norm_mul, norm_eM, one_mul,
    add_comm (1 : ℂ) _, ← add_comm, eM_sfr, ← norm_half_one_add_exp]

theorem f3_white {M : ℕ} [NeZero M] (ξ x : ZMod M) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ε < |sfr (ξ * (2 * x))|) : ‖f3 ξ x‖ ≤ exp (-(π ^ 2 * ε ^ 2 / 2)) := by
  rw [f3_norm, ← norm_half_one_add_exp]; exact white_cancel (sfr_abs _) hε hw

end CollatzConjecture.TaoCosine
