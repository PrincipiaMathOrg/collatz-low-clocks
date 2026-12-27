import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledRatio

/- Scaled shifted tsum squares: square closed form, square
upper bound for nonnegative constant, absolute square, and
self-product, generic and both thetas, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-19, do-not-submit until
PartialScaledRatio lands. -/

theorem geom_partial_shift_scaled_tsum_sq_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k)) ^ 2
      = (c * (p ^ k * (1 - p)⁻¹)) ^ 2 := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]

theorem geom_partial_shift_scaled_tsum_sq_le_upper
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    (∑' n : ℕ, c * p ^ (n + k)) ^ 2
      ≤ (c * (1 - p)⁻¹) ^ 2 := by
  have hnonneg : 0 ≤ ∑' n : ℕ, c * p ^ (n + k) :=
    geom_partial_shift_scaled_tsum_nonneg hp0 hp1 k hc
  have hle : (∑' n : ℕ, c * p ^ (n + k)) ≤ c * (1 - p)⁻¹ :=
    geom_partial_shift_scaled_tsum_le hp0 hp1 k hc
  exact pow_le_pow_left₀ hnonneg hle 2

theorem geom_partial_shift_scaled_tsum_abs_sq_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    |∑' n : ℕ, c * p ^ (n + k)| ^ 2
      = (|c| * (p ^ k * (1 - p)⁻¹)) ^ 2 := by
  rw [geom_partial_shift_scaled_tsum_abs_eq hp0 hp1 k c]

theorem geom_partial_shift_scaled_tsum_mul_self_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k))
        * (∑' n : ℕ, c * p ^ (n + k))
      = (c * (p ^ k * (1 - p)⁻¹)) ^ 2 := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  ring


theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_sq_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ^ 2 = (c * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹)) ^ 2 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sq_eq hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_sq_le_upper
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ^ 2 ≤ (c * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) ^ 2 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sq_le_upper hp0 hp1 k hc

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_abs_sq_eq
    (k : ℕ) (c : ℝ) :
    |∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)| ^ 2 = (|c| * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹)) ^ 2 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_abs_sq_eq hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_mul_self_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) * (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = (c * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹)) ^ 2 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_mul_self_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_sq_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ^ 2 = (c * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹)) ^ 2 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sq_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_sq_le_upper
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ^ 2 ≤ (c * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) ^ 2 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sq_le_upper hp0 hp1 k hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_abs_sq_eq
    (k : ℕ) (c : ℝ) :
    |∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)| ^ 2 = (|c| * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹)) ^ 2 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_abs_sq_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_mul_self_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) * (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = (c * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹)) ^ 2 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_mul_self_eq hp0 hp1 k c
