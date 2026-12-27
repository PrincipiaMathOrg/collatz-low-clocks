import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledZpow

/- Scaled shifted tsum square roots: sqrt closed form,
sqrt squared (c >= 0), nonnegativity, sqrt of constant
times tail, generic and both thetas, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed. -/

theorem geom_partial_shift_scaled_tsum_sqrt_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    Real.sqrt (∑' n : ℕ, c * p ^ (n + k)) = Real.sqrt (c * (p ^ k * (1 - p)⁻¹)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]

theorem geom_partial_shift_scaled_tsum_sqrt_sq_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (Real.sqrt (∑' n : ℕ, c * p ^ (n + k))) ^ 2 = c * (p ^ k * (1 - p)⁻¹) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  apply Real.sq_sqrt
  positivity

theorem geom_partial_shift_scaled_tsum_sqrt_nonneg
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    0 ≤ Real.sqrt (∑' n : ℕ, c * p ^ (n + k)) := Real.sqrt_nonneg _

theorem geom_partial_shift_scaled_tsum_sqrt_mul_const_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (c * (p ^ k * (1 - p)⁻¹)) = Real.sqrt c * Real.sqrt (p ^ k * (1 - p)⁻¹) := by
  rw [Real.sqrt_mul hc]

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_sqrt_eq
    (k : ℕ) (c : ℝ) :
    Real.sqrt (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = Real.sqrt (c * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sqrt_eq hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_sqrt_sq_eq
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (Real.sqrt (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))) ^ 2 = c * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sqrt_sq_eq hp0 hp1 k hc

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_sqrt_nonneg
    (k : ℕ) (c : ℝ) :
    0 ≤ Real.sqrt (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := Real.sqrt_nonneg _

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_sqrt_mul_const_eq
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (c * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹)) = Real.sqrt c * Real.sqrt ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sqrt_mul_const_eq hp0 hp1 k hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_sqrt_eq
    (k : ℕ) (c : ℝ) :
    Real.sqrt (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = Real.sqrt (c * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sqrt_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_sqrt_sq_eq
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (Real.sqrt (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))) ^ 2 = c * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sqrt_sq_eq hp0 hp1 k hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_sqrt_nonneg
    (k : ℕ) (c : ℝ) :
    0 ≤ Real.sqrt (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := Real.sqrt_nonneg _

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_sqrt_mul_const_eq
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (c * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹)) = Real.sqrt c * Real.sqrt ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sqrt_mul_const_eq hp0 hp1 k hc
