import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledDecay

/- Scaled shifted tsum linearity in the constant: add, mul,
neg and sub, generic and both thetas, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-19, do-not-submit until
PartialScaledDecay lands. -/

theorem geom_partial_shift_scaled_tsum_add_const
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (c d : ℝ) :
    (∑' n : ℕ, (c + d) * p ^ (n + k))
      = (∑' n : ℕ, c * p ^ (n + k))
        + (∑' n : ℕ, d * p ^ (n + k)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k (c + d),
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d]
  ring

theorem geom_partial_shift_scaled_tsum_mul_const
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (a c : ℝ) :
    (∑' n : ℕ, (a * c) * p ^ (n + k))
      = a * (∑' n : ℕ, c * p ^ (n + k)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k (a * c),
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  ring

theorem geom_partial_shift_scaled_tsum_neg_const
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (c : ℝ) :
    (∑' n : ℕ, (-c) * p ^ (n + k))
      = -(∑' n : ℕ, c * p ^ (n + k)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k (-c),
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  ring

theorem geom_partial_shift_scaled_tsum_sub_const
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (c d : ℝ) :
    (∑' n : ℕ, (c - d) * p ^ (n + k))
      = (∑' n : ℕ, c * p ^ (n + k))
        - (∑' n : ℕ, d * p ^ (n + k)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k (c - d),
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d]
  ring

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_add_const
    (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, (c + d) * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) + (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_add_const hp0 hp1 k c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_mul_const
    (k : ℕ) (a c : ℝ) :
    (∑' n : ℕ, (a * c) * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = a * (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_mul_const hp0 hp1 k a c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_neg_const
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, (-c) * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = -(∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_neg_const hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_sub_const
    (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, (c - d) * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) - (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sub_const hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_add_const
    (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, (c + d) * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) + (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_add_const hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_mul_const
    (k : ℕ) (a c : ℝ) :
    (∑' n : ℕ, (a * c) * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = a * (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_mul_const hp0 hp1 k a c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_neg_const
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, (-c) * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = -(∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_neg_const hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_sub_const
    (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, (c - d) * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) - (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sub_const hp0 hp1 k c d
