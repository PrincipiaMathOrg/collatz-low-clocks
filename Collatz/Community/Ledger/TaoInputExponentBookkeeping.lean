import Mathlib

/-!
# Exponent bookkeeping for the Tao-input bound (9) (n-0a090c78b7)

Write `x = log Y`.
* `exp_bound`: if `x > 0` and `K ≥ 200 (A log x + log 201)`, then
  `201 · exp(-0.005 K) ≤ x^(-A)`.
* `holder_absorb`: if `0 < α ≤ 1`, `0 ≤ C`, `0 ≤ K ≤ C log x` and `x ≥ max C 1`
  (i.e. `Y ≥ exp(max C 1)`), then `(K · x^(-(A+2)/α))^α ≤ x^(-A)`.
* `rho_lt_one`: `ρ = 3^0.55 / 2 < 1`.
* `two_rho_pow_sixteen`: `2 ρ^16 < 0.49`.
-/

namespace TaoInputExponentBookkeeping

theorem exp_bound (A K x : ℝ) (hx : 0 < x)
    (hK : 200 * (A * Real.log x + Real.log 201) ≤ K) :
    201 * Real.exp (-0.005 * K) ≤ x ^ (-A) := by
  rw [Real.rpow_def_of_pos hx]
  have h201 : (201 : ℝ) = Real.exp (Real.log 201) := (Real.exp_log (by norm_num)).symm
  rw [h201, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem holder_absorb (α A C K x : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hK0 : 0 ≤ K) (hK : K ≤ C * Real.log x) (hx : max C 1 ≤ x) :
    (K * x ^ (-((A + 2) / α))) ^ α ≤ x ^ (-A) := by
  have hx1 : 1 ≤ x := le_trans (le_max_right C 1) hx
  have hx0 : 0 < x := by linarith
  have hCx : C ≤ x := le_trans (le_max_left C 1) hx
  have hlog : Real.log x ≤ x := by
    have := Real.log_le_sub_one_of_pos hx0; linarith
  have hK2 : K ≤ x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    calc K ≤ C * Real.log x := hK
      _ ≤ C * x := mul_le_mul_of_nonneg_left hlog hC
      _ ≤ x * x := mul_le_mul_of_nonneg_right hCx hx0.le
      _ = x ^ 2 := by ring
  have h2a : (2 : ℝ) ≤ 2 / α := by
    rw [le_div_iff₀ hα]; linarith
  have hKa : K ≤ x ^ (2 / α) := le_trans hK2 (Real.rpow_le_rpow_of_exponent_le hx1 h2a)
  have hKpow : K ^ α ≤ x ^ (2 : ℝ) := by
    calc K ^ α ≤ (x ^ (2 / α)) ^ α := Real.rpow_le_rpow hK0 hKa hα.le
      _ = x ^ (2 : ℝ) := by rw [← Real.rpow_mul hx0.le, div_mul_cancel₀ _ hα.ne']
  have e : (K * x ^ (-((A + 2) / α))) ^ α = K ^ α * x ^ (-(A + 2)) := by
    rw [Real.mul_rpow hK0 (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le, neg_mul,
      div_mul_cancel₀ _ hα.ne']
  rw [e]
  calc K ^ α * x ^ (-(A + 2)) ≤ x ^ (2 : ℝ) * x ^ (-(A + 2)) :=
        mul_le_mul_of_nonneg_right hKpow (Real.rpow_nonneg hx0.le _)
    _ = x ^ (-A) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring

theorem three_rpow_lt_two : (3 : ℝ) ^ (11 / 20 : ℝ) < 2 := by
  have h20 : ((3 : ℝ) ^ (11 / 20 : ℝ)) ^ (20 : ℕ) = 3 ^ 11 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (11 / 20 : ℝ) * ((20 : ℕ) : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlt : ((3 : ℝ) ^ (11 / 20 : ℝ)) ^ (20 : ℕ) < 2 ^ 20 := by rw [h20]; norm_num
  first
    | exact lt_of_pow_lt_pow_left₀ 20 (by norm_num) hlt
    | exact lt_of_pow_lt_pow_left 20 (by norm_num) hlt

theorem rho_lt_one : (3 : ℝ) ^ (11 / 20 : ℝ) / 2 < 1 := by
  have := three_rpow_lt_two
  linarith

theorem two_rho_pow_sixteen : 2 * ((3 : ℝ) ^ (11 / 20 : ℝ) / 2) ^ 16 < 49 / 100 := by
  have e : ((3 : ℝ) ^ (11 / 20 : ℝ)) ^ (16 : ℕ) = (3 : ℝ) ^ (44 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h5 : ((3 : ℝ) ^ (44 / 5 : ℝ)) ^ (5 : ℕ) = 3 ^ 44 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (44 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((44 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlt : ((3 : ℝ) ^ (44 / 5 : ℝ)) ^ (5 : ℕ) < 16056 ^ 5 := by rw [h5]; norm_num
  have ha : (3 : ℝ) ^ (44 / 5 : ℝ) < 16056 := by
    first
      | exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hlt
      | exact lt_of_pow_lt_pow_left 5 (by norm_num) hlt
  rw [div_pow, e]
  have h2 : 2 * ((3 : ℝ) ^ (44 / 5 : ℝ) / 2 ^ 16) = (3 : ℝ) ^ (44 / 5 : ℝ) / 32768 := by ring
  rw [h2, div_lt_iff₀ (by norm_num)]
  linarith

end TaoInputExponentBookkeeping
