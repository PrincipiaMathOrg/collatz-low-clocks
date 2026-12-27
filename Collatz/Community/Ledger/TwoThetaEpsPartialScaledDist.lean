import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledMinMax

/- Scaled shifted tsum distance: dist commutes with the positive
geometric tail factor, generic and both thetas, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed. -/

theorem geom_partial_shift_scaled_tsum_dist_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    dist (∑' n : ℕ, c * p ^ (n + k)) (∑' n : ℕ, d * p ^ (n + k)) = dist c d * (p ^ k * (1 - p)⁻¹) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d, Real.dist_eq, Real.dist_eq,
    ← sub_mul, abs_mul]
  congr 1
  rw [abs_of_nonneg (by positivity)]

theorem geom_partial_shift_scaled_tsum_dist_le_of_abs_sub_le
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d e : ℝ)
    (h : |c - d| ≤ e) :
    dist (∑' n : ℕ, c * p ^ (n + k)) (∑' n : ℕ, d * p ^ (n + k)) ≤ e * (p ^ k * (1 - p)⁻¹) := by
  rw [geom_partial_shift_scaled_tsum_dist_eq hp0 hp1 k c d, Real.dist_eq]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem geom_partial_shift_scaled_tsum_dist_pos_of_ne
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) {c d : ℝ} (h : c ≠ d) :
    0 < dist (∑' n : ℕ, c * p ^ (n + k)) (∑' n : ℕ, d * p ^ (n + k)) := by
  rw [geom_partial_shift_scaled_tsum_dist_eq hp0 hp1 k c d]
  apply mul_pos (dist_pos.mpr h)
  positivity

theorem geom_partial_shift_scaled_tsum_dist_eq_zero_iff
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    dist (∑' n : ℕ, c * p ^ (n + k)) (∑' n : ℕ, d * p ^ (n + k)) = 0 ↔ c = d := by
  rw [geom_partial_shift_scaled_tsum_dist_eq hp0 hp1 k c d]
  have hF : (p ^ k * (1 - p)⁻¹) ≠ 0 := ne_of_gt (by positivity)
  simp [mul_eq_zero, hF, dist_eq_zero]

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_dist_eq (k : ℕ) (c d : ℝ) :
    dist (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = dist c d * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_dist_eq hp0 hp1 k c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_dist_le_of_abs_sub_le
    (k : ℕ) (c d e : ℝ) (h : |c - d| ≤ e) :
    dist (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ≤ e * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_dist_le_of_abs_sub_le hp0 hp1 k c d e h

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_dist_pos_of_ne
    (k : ℕ) {c d : ℝ} (h : c ≠ d) :
    0 < dist (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_dist_pos_of_ne hp0 hp1 k h

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_dist_eq_zero_iff
    (k : ℕ) (c d : ℝ) :
    dist (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = 0 ↔ c = d := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_dist_eq_zero_iff hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_dist_eq (k : ℕ) (c d : ℝ) :
    dist (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = dist c d * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_dist_eq hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_dist_le_of_abs_sub_le
    (k : ℕ) (c d e : ℝ) (h : |c - d| ≤ e) :
    dist (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ≤ e * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_dist_le_of_abs_sub_le hp0 hp1 k c d e h

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_dist_pos_of_ne
    (k : ℕ) {c d : ℝ} (h : c ≠ d) :
    0 < dist (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_dist_pos_of_ne hp0 hp1 k h

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_dist_eq_zero_iff
    (k : ℕ) (c d : ℝ) :
    dist (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = 0 ↔ c = d := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_dist_eq_zero_iff hp0 hp1 k c d
