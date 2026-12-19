import Mathlib

/-!
# Periodised Laplace identity

Formalization of the identity clause of `lean-763c3b593845`
(jackrichardson's `n-084385a5ae`): with `p = log 2 / log 3`,
entropy `h = h₂(p)`, `a = log (3/2)`, `b = log 2`, `L = log 3`,
`t = log (p / (1 - p)) / L` and `s k = t + 2πi k / L`,

`(1 - p) * exp (s k * b) = p * exp (-(s k * a)) = 2^{-h} * exp (2πi k p)`

for every integer `k`, and the bracket `1 - (1-p)e^{s_k b} - p e^{-s_k a}`
is nonzero (its modulus is at least `2^{1-h} - 1 > 0`, since `h < 1`).

The remaining support clause of that part (infinitely many nonzero
Fourier coefficients of a positive `L¹` function vanishing on `(b, L)`)
needs `L¹` Fourier uniqueness on the torus; see the hand-off on the part.
Neither row-314 callback is discharged; Collatz is not proved.
-/

namespace FourierIdentity

open Real Complex

/-- `p = log 2 / log 3`. -/
noncomputable def p : ℝ := Real.log 2 / Real.log 3

/-- `b = log 2`. -/
noncomputable def bb : ℝ := Real.log 2

/-- `L = log 3`. -/
noncomputable def LL : ℝ := Real.log 3

/-- `a = log (3/2)`. -/
noncomputable def aa : ℝ := Real.log (3 / 2)

/-- Binary entropy `h₂(x) = -(x log₂ x + (1-x) log₂ (1-x))`. -/
noncomputable def hh (x : ℝ) : ℝ := -(x * Real.logb 2 x + (1 - x) * Real.logb 2 (1 - x))

/-- `t = log (p / (1-p)) / L`. -/
noncomputable def tt : ℝ := Real.log (p / (1 - p)) / LL

/-- `s k = t + 2πi k / L`. -/
noncomputable def ss (k : ℤ) : ℂ := (tt : ℂ) + ((2 * Real.pi * (k : ℝ) / LL : ℝ) : ℂ) * Complex.I

/-- Phase `exp (2πi k p)`. -/
noncomputable def phase (k : ℤ) : ℂ :=
  Complex.exp (((2 * Real.pi * (k : ℝ) * p : ℝ) : ℂ) * Complex.I)

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

lemma log2_ne : Real.log 2 ≠ 0 := ne_of_gt log2_pos

lemma log3_ne : Real.log 3 ≠ 0 := ne_of_gt log3_pos

lemma hLL0 : LL ≠ 0 := ne_of_gt log3_pos

lemma hp_def : p = Real.log 2 / Real.log 3 := rfl

lemma hp_pos : 0 < p := by
  rw [hp_def]
  exact div_pos log2_pos log3_pos

lemma hp_lt_one : p < 1 := by
  rw [hp_def, div_lt_one log3_pos]
  exact Real.log_lt_log (by norm_num) (by norm_num)

lemma h1p_pos : 0 < 1 - p := by linarith [hp_lt_one]

lemma hbL : bb / LL = p := rfl

lemma hb_eq : bb = p * LL := by
  show Real.log 2 = (Real.log 2 / Real.log 3) * Real.log 3
  rw [div_mul_cancel₀ _ log3_ne]

lemma haL : aa / LL = 1 - p := by
  have haa : aa = Real.log 3 - Real.log 2 := by
    show Real.log (3 / 2 : ℝ) = _
    rw [Real.log_div (by norm_num) (by norm_num)]
  show aa / LL = 1 - p
  rw [haa]
  show (Real.log 3 - Real.log 2) / Real.log 3 = 1 - Real.log 2 / Real.log 3
  field_simp

lemma ha_eq : aa = (1 - p) * LL := by
  rw [← haL, div_mul_cancel₀ _ hLL0]

lemma hp_ne_half : p ≠ 1 / 2 := by
  intro h
  rw [hp_def, div_eq_iff log3_ne] at h
  have h43 : Real.exp (Real.log 3) = 4 := by
    have h2l : (2 : ℝ) * Real.log 2 = Real.log 3 := by linarith [h]
    rw [← h2l, show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring,
      Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h43
  norm_num at h43

lemma hh_key : -(hh p) * Real.log 2 =
    p * Real.log p + (1 - p) * Real.log (1 - p) := by
  have hlogb : ∀ x : ℝ, Real.logb 2 x = Real.log x / Real.log 2 := fun x => rfl
  show -(-(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))) * Real.log 2 = _
  rw [hlogb, hlogb]
  field_simp

lemma log_lt_sub_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    Real.log x < x - 1 := by
  by_contra hle
  rw [not_lt] at hle
  have h1 : Real.exp (x - 1) ≤ x := by
    have hle' : Real.exp (x - 1) ≤ Real.exp (Real.log x) :=
      Real.exp_le_exp.mpr hle
    rwa [Real.exp_log hx] at hle'
  have h2 : x < Real.exp (x - 1) := by
    have hne : x - 1 ≠ 0 := by
      intro hh0
      apply hx1
      linarith
    have hlt := Real.add_one_lt_exp hne
    linarith [hlt]
  linarith [h1, h2]

lemma hh_lt_one : hh p < 1 := by
  have key1 : p - 1 / 2 < p * Real.log (2 * p) := by
    have hne1 : (1 : ℝ) / (2 * p) ≠ 1 := by
      intro h
      apply hp_ne_half
      have hp0 : (2 : ℝ) * p ≠ 0 :=
        mul_ne_zero (by norm_num) (ne_of_gt hp_pos)
      field_simp [hp0] at h
      have hp0' : p ≠ 0 := ne_of_gt hp_pos
      field_simp [hp0'] at h
      linarith [h]
    have hlt : Real.log (1 / (2 * p)) < 1 / (2 * p) - 1 :=
      log_lt_sub_one (div_pos (by norm_num) (mul_pos (by norm_num) hp_pos)) hne1
    have hlog : -Real.log (1 / (2 * p)) = Real.log (2 * p) := by
      rw [one_div, Real.log_inv, neg_neg]
    have hgt : 1 - 1 / (2 * p) < Real.log (2 * p) := by
      rw [← hlog]
      linarith [hlt]
    have hmul := mul_lt_mul_of_pos_left hgt hp_pos
    have heq : p * (1 - 1 / (2 * p)) = p - 1 / 2 := by
      field_simp [ne_of_gt hp_pos] <;> ring_nf
    rwa [heq] at hmul
  have key2 : (1 - p) - 1 / 2 ≤ (1 - p) * Real.log (2 * (1 - p)) := by
    have hle : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
      Real.log_le_sub_one_of_pos
        (div_pos (by norm_num) (mul_pos (by norm_num) h1p_pos))
    have hlog : -Real.log (1 / (2 * (1 - p))) = Real.log (2 * (1 - p)) := by
      rw [one_div, Real.log_inv, neg_neg]
    have hge : 1 - 1 / (2 * (1 - p)) ≤ Real.log (2 * (1 - p)) := by
      rw [← hlog]
      linarith [hle]
    have hmul := mul_le_mul_of_nonneg_left hge h1p_pos.le
    have heq : (1 - p) * (1 - 1 / (2 * (1 - p))) = (1 - p) - 1 / 2 := by
      field_simp [ne_of_gt h1p_pos] <;> ring_nf
    rwa [heq] at hmul
  have hS : 0 < p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) := by
    linarith [key1, key2]
  have hSeq : p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) =
      (1 - hh p) * Real.log 2 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hp_pos),
      Real.log_mul (by norm_num) (ne_of_gt h1p_pos)]
    calc p * (Real.log 2 + Real.log p) + (1 - p) * (Real.log 2 + Real.log (1 - p))
        = Real.log 2 + (p * Real.log p + (1 - p) * Real.log (1 - p)) := by ring
      _ = Real.log 2 + (-(hh p) * Real.log 2) := by rw [hh_key]
      _ = (1 - hh p) * Real.log 2 := by ring
  rw [hSeq] at hS
  have hpos := pos_of_mul_pos_left hS log2_pos.le
  linarith [hpos]

lemma two_pow_neg_hh : (2 : ℝ) ^ (-(hh p) : ℝ) =
    p ^ p * (1 - p) ^ (1 - p) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos hp_pos, Real.rpow_def_of_pos h1p_pos,
    ← Real.exp_add]
  congr 1
  have hk := hh_key
  linarith [hk]

lemma two_pow_neg_hh_gt : (1 : ℝ) / 2 < (2 : ℝ) ^ (-(hh p) : ℝ) := by
  have h1 : (2 : ℝ) ^ (-1 : ℝ) < (2 : ℝ) ^ (-(hh p) : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith [hh_lt_one])
  have h2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
    rw [Real.rpow_neg_one]
    norm_num
  rwa [h2] at h1

lemma exp_tb : Real.exp (tt * bb) = (p / (1 - p)) ^ p := by
  have hz : (0 : ℝ) < p / (1 - p) := div_pos hp_pos h1p_pos
  rw [Real.rpow_def_of_pos hz]
  congr 1
  have htt : tt = Real.log (p / (1 - p)) / LL := rfl
  rw [htt, hb_eq]
  field_simp [hLL0] <;> ring_nf

lemma exp_mta : Real.exp (-(tt * aa)) = ((1 - p) / p) ^ (1 - p) := by
  have hz : (0 : ℝ) < (1 - p) / p := div_pos h1p_pos hp_pos
  rw [Real.rpow_def_of_pos hz]
  congr 1
  have htt : tt * aa = Real.log (p / (1 - p)) * (1 - p) := by
    have htt' : tt = Real.log (p / (1 - p)) / LL := rfl
    rw [htt', ha_eq]
    field_simp [hLL0] <;> ring_nf
  rw [htt]
  have hlog : Real.log ((1 - p) / p) = -Real.log (p / (1 - p)) := by
    rw [Real.log_div (ne_of_gt h1p_pos) (ne_of_gt hp_pos),
      Real.log_div (ne_of_gt hp_pos) (ne_of_gt h1p_pos)]
    ring
  rw [hlog]
  ring

lemma ident1_real : (1 - p) * Real.exp (tt * bb) =
    (2 : ℝ) ^ (-(hh p) : ℝ) := by
  rw [exp_tb, two_pow_neg_hh, Real.div_rpow hp_pos.le h1p_pos.le]
  have hC : (1 - p : ℝ) = (1 - p) ^ (1 - p) * (1 - p) ^ p := by
    rw [← Real.rpow_add h1p_pos, show (1 - p) + p = (1 : ℝ) by ring,
      Real.rpow_one]
  have hB : ((1 - p : ℝ)) ^ p ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos h1p_pos _)
  calc (1 - p) * (p ^ p / (1 - p) ^ p)
      = p ^ p * ((1 - p) / (1 - p) ^ p) := by ring
    _ = p ^ p * (1 - p) ^ (1 - p) := by
        congr 1
        rw [div_eq_iff hB]
        exact hC

lemma ident2_real : p * Real.exp (-(tt * aa)) =
    (2 : ℝ) ^ (-(hh p) : ℝ) := by
  rw [exp_mta, two_pow_neg_hh, Real.div_rpow h1p_pos.le hp_pos.le]
  have hC : p = p ^ p * p ^ (1 - p) := by
    rw [← Real.rpow_add hp_pos, show p + (1 - p) = (1 : ℝ) by ring,
      Real.rpow_one]
  have hB : (p : ℝ) ^ (1 - p) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hp_pos _)
  calc p * ((1 - p) ^ (1 - p) / p ^ (1 - p))
      = (1 - p) ^ (1 - p) * (p / p ^ (1 - p)) := by ring
    _ = (1 - p) ^ (1 - p) * p ^ p := by
        congr 1
        rw [div_eq_iff hB]
        exact hC
    _ = p ^ p * (1 - p) ^ (1 - p) := by ring

lemma exp_neg_two_pi_int_mul_I (n : ℤ) :
    Complex.exp (((-(2 * Real.pi * (n : ℝ)) : ℝ) : ℂ) * Complex.I) = 1 := by
  have hc : Real.cos (-(2 * Real.pi * (n : ℝ))) = 1 := by
    rw [Real.cos_neg, show (2 : ℝ) * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring,
      Real.cos_int_mul_two_pi]
  have hs : Real.sin (-(2 * Real.pi * (n : ℝ))) = 0 := by
    have hsq : Real.sin (-(2 * Real.pi * (n : ℝ))) ^ 2 = 0 := by
      rw [Real.sin_sq, hc]
      norm_num
    by_contra hne
    have h2 : Real.sin (-(2 * Real.pi * (n : ℝ))) *
        Real.sin (-(2 * Real.pi * (n : ℝ))) ≠ 0 := mul_ne_zero hne hne
    rw [← pow_two] at h2
    exact h2 hsq
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  simp

lemma phase_norm (k : ℤ) : ‖phase k‖ = 1 := by
  show ‖Complex.exp (((2 * Real.pi * (k : ℝ) * p : ℝ) : ℂ) * Complex.I)‖ = 1
  rw [Complex.norm_exp]
  simp

lemma exp_sb (k : ℤ) :
    Complex.exp (ss k * (bb : ℂ)) = (Real.exp (tt * bb) : ℂ) * phase k := by
  have harg : ss k * (bb : ℂ) =
      ((tt * bb : ℝ) : ℂ) + (((2 * Real.pi * (k : ℝ) * p : ℝ)) : ℂ) * Complex.I := by
    have hss : ss k = (tt : ℂ) + ((2 * Real.pi * (k : ℝ) / LL : ℝ) : ℂ) * Complex.I := rfl
    rw [hss, Complex.ext_iff]
    constructor
    · simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.mul_I_re, Complex.mul_I_im]
    · simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.mul_I_re, Complex.mul_I_im]
      rw [hb_eq]
      field_simp [hLL0] <;> ring_nf
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp]
  rfl

lemma exp_msa (k : ℤ) :
    Complex.exp (-(ss k * (aa : ℂ))) =
      (Real.exp (-(tt * aa)) : ℂ) * phase k := by
  have harg : -(ss k * (aa : ℂ)) =
      ((-(tt * aa) : ℝ) : ℂ) +
        (((2 * Real.pi * (k : ℝ) * p - 2 * Real.pi * (k : ℝ) : ℝ)) : ℂ) *
          Complex.I := by
    have hss : ss k = (tt : ℂ) + ((2 * Real.pi * (k : ℝ) / LL : ℝ) : ℂ) * Complex.I := rfl
    rw [hss, Complex.ext_iff]
    constructor
    · simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.mul_I_re, Complex.mul_I_im, Complex.neg_re, Complex.neg_im]
    · simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.mul_I_re, Complex.mul_I_im, Complex.neg_re, Complex.neg_im]
      rw [ha_eq]
      field_simp [hLL0] <;> ring_nf
  have hsplit : (((2 * Real.pi * (k : ℝ) * p - 2 * Real.pi * (k : ℝ) : ℝ)) : ℂ) *
        Complex.I =
      (((2 * Real.pi * (k : ℝ) * p : ℝ)) : ℂ) * Complex.I +
        ((-(2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, hsplit, Complex.exp_add,
    exp_neg_two_pi_int_mul_I, mul_one]
  rfl

lemma identity_b (k : ℤ) :
    ((1 - p : ℝ) : ℂ) * Complex.exp (ss k * (bb : ℂ)) =
      (((2 : ℝ) ^ (-(hh p) : ℝ) : ℝ) : ℂ) * phase k := by
  rw [exp_sb]
  have hcast : ((1 - p : ℝ) : ℂ) * ((Real.exp (tt * bb) : ℂ) * phase k) =
      (((1 - p) * Real.exp (tt * bb) : ℝ) : ℂ) * phase k := by
    push_cast
    ring
  rw [hcast, ident1_real]

lemma identity_a (k : ℤ) :
    ((p : ℝ) : ℂ) * Complex.exp (-(ss k * (aa : ℂ))) =
      (((2 : ℝ) ^ (-(hh p) : ℝ) : ℝ) : ℂ) * phase k := by
  rw [exp_msa]
  have hcast : ((p : ℝ) : ℂ) * ((Real.exp (-(tt * aa)) : ℂ) * phase k) =
      (((p) * Real.exp (-(tt * aa)) : ℝ) : ℂ) * phase k := by
    push_cast
    ring
  rw [hcast, ident2_real]

lemma bracket_ne (k : ℤ) :
    (1 : ℂ) - ((1 - p : ℝ) : ℂ) * Complex.exp (ss k * (bb : ℂ)) -
        ((p : ℝ) : ℂ) * Complex.exp (-(ss k * (aa : ℂ))) ≠ 0 := by
  rw [identity_b, identity_a]
  intro hzero
  set w : ℂ := (((2 : ℝ) ^ (-(hh p) : ℝ) : ℝ) : ℂ) * phase k with hw
  have h2w : (2 : ℂ) * w = 1 := by linear_combination -hzero
  have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(hh p) : ℝ) :=
    le_of_lt (Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) _)
  have hwnorm : ‖w‖ = (2 : ℝ) ^ (-(hh p) : ℝ) := by
    rw [hw, Complex.norm_mul, phase_norm, mul_one]
    simp [Real.norm_eq_abs, abs_of_nonneg hpos2]
  have hnorm2 : ‖(2 : ℂ) * w‖ = 1 := by
    rw [h2w]
    exact norm_one
  rw [Complex.norm_mul, Complex.norm_two, hwnorm] at hnorm2
  have hgt := two_pow_neg_hh_gt
  linarith [hnorm2, hgt]

end FourierIdentity
