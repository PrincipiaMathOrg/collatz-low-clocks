import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledInv

/- Scaled shifted tsum negation: negated tail, subtraction,
negated power, absolute negation, generic and both
thetas, a068 Below consumer. Arithmetic only;
cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until PartialScaledInv lands. -/

theorem geom_partial_shift_scaled_tsum_neg_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    -(∑' n : ℕ, c * p ^ (n + k)) = (-c) * (p ^ k * (1 - p)⁻¹) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  ring

theorem geom_partial_shift_scaled_tsum_sub_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    d - (∑' n : ℕ, c * p ^ (n + k)) = d - c * (p ^ k * (1 - p)⁻¹) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]

theorem geom_partial_shift_scaled_tsum_neg_pow_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k m : ℕ) (c : ℝ) :
    (-(∑' n : ℕ, c * p ^ (n + k))) ^ m = (-1) ^ m * (∑' n : ℕ, c * p ^ (n + k)) ^ m :=
  neg_pow _ m

theorem geom_partial_shift_scaled_tsum_abs_neg_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    |(-(∑' n : ℕ, c * p ^ (n + k)))| = |c| * |(p ^ k * (1 - p)⁻¹)| := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c, abs_neg, abs_mul]

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_neg_eq
    (k : ℕ) (c : ℝ) :
    -(∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = (-c) * (((fAEps (4 / 3) 5 * fDEps (4 / 3) 5)) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_neg_eq hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_sub_eq
    (k : ℕ) (c d : ℝ) :
    d - (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = d - c * (((fAEps (4 / 3) 5 * fDEps (4 / 3) 5)) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sub_eq hp0 hp1 k c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_neg_pow_eq
    (k m : ℕ) (c : ℝ) :
    (-(∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))) ^ m = (-1) ^ m * (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ^ m := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_neg_pow_eq hp0 hp1 k m c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_abs_neg_eq
    (k : ℕ) (c : ℝ) :
    |(-(∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)))| = |c| * |(((fAEps (4 / 3) 5 * fDEps (4 / 3) 5)) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹)| := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_abs_neg_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_neg_eq
    (k : ℕ) (c : ℝ) :
    -(∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = (-c) * (((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4))) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_neg_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_sub_eq
    (k : ℕ) (c d : ℝ) :
    d - (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = d - c * (((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4))) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sub_eq hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_neg_pow_eq
    (k m : ℕ) (c : ℝ) :
    (-(∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))) ^ m = (-1) ^ m * (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ^ m := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_neg_pow_eq hp0 hp1 k m c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_abs_neg_eq
    (k : ℕ) (c : ℝ) :
    |(-(∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)))| = |c| * |(((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4))) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹)| := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_abs_neg_eq hp0 hp1 k c
