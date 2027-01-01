import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledNeg

/- Scaled shifted tsum integer powers: zpow closed form,
one, negation, inverse zpow, generic and both thetas,
a068 Below consumer. Arithmetic only; cylinder/delta/
Below/cap NOT claimed. Draft lean-e 2026-12-19,
do-not-submit until PartialScaledNeg lands. -/

theorem geom_partial_shift_scaled_tsum_zpow_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) (z : ℤ) :
    (∑' n : ℕ, c * p ^ (n + k)) ^ z = c ^ z * (p ^ k * (1 - p)⁻¹) ^ z := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c, mul_zpow]

theorem geom_partial_shift_scaled_tsum_zpow_one_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k)) ^ (1 : ℤ) = c * (p ^ k * (1 - p)⁻¹) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  simp

theorem geom_partial_shift_scaled_tsum_zpow_neg_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) (z : ℤ) :
    (∑' n : ℕ, c * p ^ (n + k)) ^ (-z) = ((∑' n : ℕ, c * p ^ (n + k)) ^ z)⁻¹ :=
  zpow_neg _ z

theorem geom_partial_shift_scaled_tsum_inv_zpow_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) (z : ℤ) :
    ((∑' n : ℕ, c * p ^ (n + k))⁻¹) ^ z = ((∑' n : ℕ, c * p ^ (n + k)) ^ z)⁻¹ :=
  inv_zpow _ z

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_zpow_eq
    (k : ℕ) (c : ℝ) (z : ℤ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ^ z = c ^ z * (((fAEps (4 / 3) 5 * fDEps (4 / 3) 5)) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) ^ z := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_zpow_eq hp0 hp1 k c z

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_zpow_one_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ^ (1 : ℤ) = c * (((fAEps (4 / 3) 5 * fDEps (4 / 3) 5)) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_zpow_one_eq hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_zpow_neg_eq
    (k : ℕ) (c : ℝ) (z : ℤ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ^ (-z) = ((∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ^ z)⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_zpow_neg_eq hp0 hp1 k c z

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_inv_zpow_eq
    (k : ℕ) (c : ℝ) (z : ℤ) :
    ((∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))⁻¹) ^ z = ((∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ^ z)⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_inv_zpow_eq hp0 hp1 k c z

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_zpow_eq
    (k : ℕ) (c : ℝ) (z : ℤ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ^ z = c ^ z * (((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4))) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) ^ z := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_zpow_eq hp0 hp1 k c z

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_zpow_one_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ^ (1 : ℤ) = c * (((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4))) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_zpow_one_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_zpow_neg_eq
    (k : ℕ) (c : ℝ) (z : ℤ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ^ (-z) = ((∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ^ z)⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_zpow_neg_eq hp0 hp1 k c z

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_inv_zpow_eq
    (k : ℕ) (c : ℝ) (z : ℤ) :
    ((∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))⁻¹) ^ z = ((∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ^ z)⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_inv_zpow_eq hp0 hp1 k c z
