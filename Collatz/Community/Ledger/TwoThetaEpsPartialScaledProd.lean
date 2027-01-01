import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledSq

/- Scaled shifted tsum products: product of two constants'
tails closed form, nonnegative upper bound, absolute product,
and zero factor, generic and both thetas, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-19, do-not-submit until
PartialScaledSq lands. -/

theorem geom_partial_shift_scaled_tsum_mul_const_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k)) * (∑' n : ℕ, d * p ^ (n + k))
      = (c * d) * ((p ^ k * (1 - p)⁻¹) ^ 2) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d]
  ring

theorem geom_partial_shift_scaled_tsum_mul_const_le_upper
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∑' n : ℕ, c * p ^ (n + k)) * (∑' n : ℕ, d * p ^ (n + k))
      ≤ (c * (1 - p)⁻¹) * (d * (1 - p)⁻¹) := by
  have h1 : (∑' n : ℕ, c * p ^ (n + k)) ≤ c * (1 - p)⁻¹ :=
    geom_partial_shift_scaled_tsum_le hp0 hp1 k hc
  have h2 : (∑' n : ℕ, d * p ^ (n + k)) ≤ d * (1 - p)⁻¹ :=
    geom_partial_shift_scaled_tsum_le hp0 hp1 k hd
  have hn1 : (0 : ℝ) ≤ (∑' n : ℕ, d * p ^ (n + k)) :=
    geom_partial_shift_scaled_tsum_nonneg hp0 hp1 k hd
  have hn2 : (0 : ℝ) ≤ c * (1 - p)⁻¹ :=
    mul_nonneg hc (inv_nonneg.mpr (sub_nonneg.mpr hp1.le))
  exact mul_le_mul h1 h2 hn1 hn2

theorem geom_partial_shift_scaled_tsum_abs_mul_const_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    |(∑' n : ℕ, c * p ^ (n + k))| * |(∑' n : ℕ, d * p ^ (n + k))|
      = (|c| * |d|) * ((p ^ k * (1 - p)⁻¹) ^ 2) := by
  rw [geom_partial_shift_scaled_tsum_abs_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_abs_eq hp0 hp1 k d]
  ring

theorem geom_partial_shift_scaled_tsum_mul_zero_const
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k)) * (∑' n : ℕ, (0 : ℝ) * p ^ (n + k)) = 0 := by
  rw [geom_partial_shift_scaled_tsum_eq_zero hp0 hp1 k, mul_zero]

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_mul_const_eq
    (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) * (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = (c * d) * (((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) ^ 2) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_mul_const_eq hp0 hp1 k c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_mul_const_le_upper
    (k : ℕ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) * (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ≤ (c * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) * (d * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_mul_const_le_upper hp0 hp1 k hc hd

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_abs_mul_const_eq
    (k : ℕ) (c d : ℝ) :
    |(∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))| * |(∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))| = (|c| * |d|) * (((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) ^ 2) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_abs_mul_const_eq hp0 hp1 k c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_mul_zero_const
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) * (∑' n : ℕ, (0 : ℝ) * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = 0 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_mul_zero_const hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_mul_const_eq
    (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) * (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = (c * d) * (((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) ^ 2) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_mul_const_eq hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_mul_const_le_upper
    (k : ℕ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) * (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ≤ (c * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) * (d * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_mul_const_le_upper hp0 hp1 k hc hd

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_abs_mul_const_eq
    (k : ℕ) (c d : ℝ) :
    |(∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))| * |(∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))| = (|c| * |d|) * (((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) ^ 2) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_abs_mul_const_eq hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_mul_zero_const
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) * (∑' n : ℕ, (0 : ℝ) * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = 0 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_mul_zero_const hp0 hp1 k c
