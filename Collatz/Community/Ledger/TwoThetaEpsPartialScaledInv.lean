import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledPowMul

/- Scaled shifted tsum inverses: inverse, inverse power,
power of inverse, division by tail, generic and both
thetas, a068 Below consumer. Arithmetic only;
cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until PartialScaledPowMul lands. -/

theorem geom_partial_shift_scaled_tsum_inv_recip_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k))⁻¹ = c⁻¹ * (p ^ k * (1 - p)⁻¹)⁻¹ := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c, mul_inv_rev, mul_comm]

theorem geom_partial_shift_scaled_tsum_inv_pow_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k m : ℕ) (c : ℝ) :
    ((∑' n : ℕ, c * p ^ (n + k)) ^ m)⁻¹ = (c ^ m)⁻¹ * ((p ^ k * (1 - p)⁻¹) ^ m)⁻¹ := by
  rw [geom_partial_shift_scaled_tsum_pow_eq hp0 hp1 k m c, mul_inv_rev, mul_comm]

theorem geom_partial_shift_scaled_tsum_pow_inv_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k m : ℕ) (c : ℝ) :
    ((∑' n : ℕ, c * p ^ (n + k))⁻¹) ^ m = (c⁻¹) ^ m * ((p ^ k * (1 - p)⁻¹)⁻¹) ^ m := by
  rw [geom_partial_shift_scaled_tsum_inv_recip_eq hp0 hp1 k c, mul_pow]

theorem geom_partial_shift_scaled_tsum_div_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    d / (∑' n : ℕ, c * p ^ (n + k)) = d * (c⁻¹ * (p ^ k * (1 - p)⁻¹)⁻¹) := by
  rw [div_eq_mul_inv, geom_partial_shift_scaled_tsum_inv_recip_eq hp0 hp1 k c]

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_inv_recip_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))⁻¹ = c⁻¹ * (((fAEps (4 / 3) 5 * fDEps (4 / 3) 5)) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹)⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_inv_recip_eq hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_inv_pow_eq
    (k m : ℕ) (c : ℝ) :
    ((∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ^ m)⁻¹ = (c ^ m)⁻¹ * ((((fAEps (4 / 3) 5 * fDEps (4 / 3) 5)) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) ^ m)⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_inv_pow_eq hp0 hp1 k m c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_pow_inv_eq
    (k m : ℕ) (c : ℝ) :
    ((∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))⁻¹) ^ m = (c⁻¹) ^ m * ((((fAEps (4 / 3) 5 * fDEps (4 / 3) 5)) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹)⁻¹) ^ m := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_pow_inv_eq hp0 hp1 k m c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_div_eq
    (k : ℕ) (c d : ℝ) :
    d / (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = d * (c⁻¹ * (((fAEps (4 / 3) 5 * fDEps (4 / 3) 5)) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹)⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_div_eq hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_inv_recip_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))⁻¹ = c⁻¹ * (((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4))) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹)⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_inv_recip_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_inv_pow_eq
    (k m : ℕ) (c : ℝ) :
    ((∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ^ m)⁻¹ = (c ^ m)⁻¹ * ((((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4))) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) ^ m)⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_inv_pow_eq hp0 hp1 k m c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_pow_inv_eq
    (k m : ℕ) (c : ℝ) :
    ((∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))⁻¹) ^ m = (c⁻¹) ^ m * ((((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4))) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹)⁻¹) ^ m := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_pow_inv_eq hp0 hp1 k m c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_div_eq
    (k : ℕ) (c d : ℝ) :
    d / (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = d * (c⁻¹ * (((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4))) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹)⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_div_eq hp0 hp1 k c d
