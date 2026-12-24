import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledCompare

/- Scaled shifted tsum max/min in scale: max/min commutes with the
positive geometric tail factor, generic and both thetas, a068 Below
consumer. Arithmetic only; cylinder/delta/Below/cap NOT claimed. -/

theorem geom_partial_shift_scaled_tsum_max_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, max c d * p ^ (n + k)) =
      max (∑' n : ℕ, c * p ^ (n + k)) (∑' n : ℕ, d * p ^ (n + k)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k (max c d),
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d]
  have hP : 0 ≤ p ^ k * (1 - p)⁻¹ := by positivity
  exact max_mul_of_nonneg c d hP

theorem geom_partial_shift_scaled_tsum_min_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, min c d * p ^ (n + k)) =
      min (∑' n : ℕ, c * p ^ (n + k)) (∑' n : ℕ, d * p ^ (n + k)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k (min c d),
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d]
  have hP : 0 ≤ p ^ k * (1 - p)⁻¹ := by positivity
  exact min_mul_of_nonneg c d hP

theorem geom_partial_shift_scaled_tsum_le_max
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k)) ≤ (∑' n : ℕ, max c d * p ^ (n + k)) :=
  geom_partial_shift_scaled_tsum_le_of_c_le hp0 hp1 k (le_max_left c d)

theorem geom_partial_shift_scaled_tsum_min_le
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, min c d * p ^ (n + k)) ≤ (∑' n : ℕ, c * p ^ (n + k)) :=
  geom_partial_shift_scaled_tsum_le_of_c_le hp0 hp1 k (min_le_left c d)

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_max_eq (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, max c d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) =
      max (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_max_eq hp0 hp1 k c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_min_eq (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, min c d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) =
      min (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_min_eq hp0 hp1 k c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_le_max (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ≤ (∑' n : ℕ, max c d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_le_max hp0 hp1 k c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_min_le (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, min c d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ≤ (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_min_le hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_max_eq (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, max c d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) =
      max (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_max_eq hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_min_eq (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, min c d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) =
      min (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_min_eq hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_le_max (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ≤ (∑' n : ℕ, max c d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_le_max hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_min_le (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, min c d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ≤ (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_min_le hp0 hp1 k c d
