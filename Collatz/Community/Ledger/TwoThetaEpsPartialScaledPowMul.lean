import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledTwoShift

/- Scaled shifted tsum power arithmetic: exponent addition,
exponent multiplication, square and cube powers, generic
and both thetas, a068 Below consumer. Arithmetic only;
cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until PartialScaledTwoShift lands. -/

theorem geom_partial_shift_scaled_tsum_pow_add_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k m n : ℕ) (c : ℝ) :
    (∑' n' : ℕ, c * p ^ (n' + k)) ^ (m + n)
      = (∑' n' : ℕ, c * p ^ (n' + k)) ^ m
        * (∑' n' : ℕ, c * p ^ (n' + k)) ^ n :=
  pow_add _ m n

theorem geom_partial_shift_scaled_tsum_pow_mul_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k m n : ℕ) (c : ℝ) :
    (∑' n' : ℕ, c * p ^ (n' + k)) ^ (m * n)
      = ((∑' n' : ℕ, c * p ^ (n' + k)) ^ m) ^ n :=
  pow_mul _ m n

theorem geom_partial_shift_scaled_tsum_pow_two_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k)) ^ 2
      = c ^ 2 * ((p ^ k * (1 - p)⁻¹) ^ 2) :=
  geom_partial_shift_scaled_tsum_pow_eq hp0 hp1 k 2 c

theorem geom_partial_shift_scaled_tsum_pow_three_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k)) ^ 3
      = c ^ 3 * ((p ^ k * (1 - p)⁻¹) ^ 3) :=
  geom_partial_shift_scaled_tsum_pow_eq hp0 hp1 k 3 c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_pow_add_eq
    (k m n : ℕ) (c : ℝ) :
    (∑' n' : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n' + k)) ^ (m + n) = (∑' n' : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n' + k)) ^ m * (∑' n' : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n' + k)) ^ n := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_pow_add_eq hp0 hp1 k m n c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_pow_mul_eq
    (k m n : ℕ) (c : ℝ) :
    (∑' n' : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n' + k)) ^ (m * n) = ((∑' n' : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n' + k)) ^ m) ^ n := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_pow_mul_eq hp0 hp1 k m n c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_pow_two_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ^ 2 = c ^ 2 * (((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) ^ 2) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_pow_two_eq hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_pow_three_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ^ 3 = c ^ 3 * (((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) ^ 3) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_pow_three_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_pow_add_eq
    (k m n : ℕ) (c : ℝ) :
    (∑' n' : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n' + k)) ^ (m + n) = (∑' n' : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n' + k)) ^ m * (∑' n' : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n' + k)) ^ n := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_pow_add_eq hp0 hp1 k m n c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_pow_mul_eq
    (k m n : ℕ) (c : ℝ) :
    (∑' n' : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n' + k)) ^ (m * n) = ((∑' n' : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n' + k)) ^ m) ^ n := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_pow_mul_eq hp0 hp1 k m n c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_pow_two_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ^ 2 = c ^ 2 * (((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) ^ 2) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_pow_two_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_pow_three_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ^ 3 = c ^ 3 * (((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) ^ 3) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_pow_three_eq hp0 hp1 k c
