import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledPow

/- Scaled shifted tsum two shifts: sum, difference, product
and absolute product of tails at two shifts, generic and
both thetas, a068 Below consumer. Arithmetic only;
cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until PartialScaledPow lands. -/

theorem geom_partial_shift_scaled_tsum_two_shift_add_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k l : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k)) + (∑' n : ℕ, d * p ^ (n + l))
      = (c * p ^ k + d * p ^ l) * (1 - p)⁻¹ := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 l d]
  ring

theorem geom_partial_shift_scaled_tsum_two_shift_sub_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k l : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k)) - (∑' n : ℕ, d * p ^ (n + l))
      = (c * p ^ k - d * p ^ l) * (1 - p)⁻¹ := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 l d]
  ring

theorem geom_partial_shift_scaled_tsum_two_shift_mul_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k l : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k)) * (∑' n : ℕ, d * p ^ (n + l))
      = (c * d) * (p ^ (k + l) * ((1 - p)⁻¹) ^ 2) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 l d, pow_add]
  ring

theorem geom_partial_shift_scaled_tsum_two_shift_abs_mul_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k l : ℕ) (c d : ℝ) :
    |(∑' n : ℕ, c * p ^ (n + k))| * |(∑' n : ℕ, d * p ^ (n + l))|
      = (|c| * |d|) * (p ^ (k + l) * ((1 - p)⁻¹) ^ 2) := by
  rw [geom_partial_shift_scaled_tsum_abs_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_abs_eq hp0 hp1 l d, pow_add]
  ring

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_two_shift_add_eq
    (k l : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) + (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + l)) = (c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k + d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ l) * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_two_shift_add_eq hp0 hp1 k l c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_two_shift_sub_eq
    (k l : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) - (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + l)) = (c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k - d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ l) * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_two_shift_sub_eq hp0 hp1 k l c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_two_shift_mul_eq
    (k l : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) * (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + l)) = (c * d) * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (k + l) * ((1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) ^ 2) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_two_shift_mul_eq hp0 hp1 k l c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_two_shift_abs_mul_eq
    (k l : ℕ) (c d : ℝ) :
    |(∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))| * |(∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + l))| = (|c| * |d|) * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (k + l) * ((1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) ^ 2) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_two_shift_abs_mul_eq hp0 hp1 k l c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_two_shift_add_eq
    (k l : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) + (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + l)) = (c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k + d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ l) * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_two_shift_add_eq hp0 hp1 k l c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_two_shift_sub_eq
    (k l : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) - (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + l)) = (c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k - d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ l) * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_two_shift_sub_eq hp0 hp1 k l c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_two_shift_mul_eq
    (k l : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) * (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + l)) = (c * d) * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (k + l) * ((1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) ^ 2) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_two_shift_mul_eq hp0 hp1 k l c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_two_shift_abs_mul_eq
    (k l : ℕ) (c d : ℝ) :
    |(∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))| * |(∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + l))| = (|c| * |d|) * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (k + l) * ((1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) ^ 2) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_two_shift_abs_mul_eq hp0 hp1 k l c d
