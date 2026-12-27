import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledExpLog

/- Scaled shifted tsum comparison in scale: le/lt/eq/iff in c,
generic and both thetas, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed. -/

theorem geom_partial_shift_scaled_tsum_le_of_c_le
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) {c d : ℝ} (h : c ≤ d) :
    (∑' n : ℕ, c * p ^ (n + k)) ≤ (∑' n : ℕ, d * p ^ (n + k)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d]
  have hP : 0 < p ^ k * (1 - p)⁻¹ := by positivity
  exact mul_le_mul_of_nonneg_right h (le_of_lt hP)

theorem geom_partial_shift_scaled_tsum_lt_of_c_lt
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) {c d : ℝ} (h : c < d) :
    (∑' n : ℕ, c * p ^ (n + k)) < (∑' n : ℕ, d * p ^ (n + k)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d]
  have hP : 0 < p ^ k * (1 - p)⁻¹ := by positivity
  exact mul_lt_mul_of_pos_right h hP

theorem geom_partial_shift_scaled_tsum_c_eq_of_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) {c d : ℝ}
    (h : (∑' n : ℕ, c * p ^ (n + k)) = (∑' n : ℕ, d * p ^ (n + k))) : c = d := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d] at h
  have hP : 0 < p ^ k * (1 - p)⁻¹ := by positivity
  exact mul_right_cancel₀ (ne_of_gt hP) h

theorem geom_partial_shift_scaled_tsum_le_iff_c_le
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k)) ≤ (∑' n : ℕ, d * p ^ (n + k)) ↔ c ≤ d := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d]
  have hP : 0 < p ^ k * (1 - p)⁻¹ := by positivity
  exact ⟨fun h => le_of_mul_le_mul_right h hP,
    fun h => mul_le_mul_of_nonneg_right h (le_of_lt hP)⟩

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_le_of_c_le (k : ℕ) {c d : ℝ} (h : c ≤ d) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ≤ (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_le_of_c_le hp0 hp1 k h

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_lt_of_c_lt (k : ℕ) {c d : ℝ} (h : c < d) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) < (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_lt_of_c_lt hp0 hp1 k h

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_c_eq_of_eq (k : ℕ) {c d : ℝ}
    (h : (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))) : c = d := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_c_eq_of_eq hp0 hp1 k h

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_le_iff_c_le (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ≤ (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ↔ c ≤ d := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_le_iff_c_le hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_le_of_c_le (k : ℕ) {c d : ℝ} (h : c ≤ d) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ≤ (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_le_of_c_le hp0 hp1 k h

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_lt_of_c_lt (k : ℕ) {c d : ℝ} (h : c < d) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) < (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_lt_of_c_lt hp0 hp1 k h

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_c_eq_of_eq (k : ℕ) {c d : ℝ}
    (h : (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))) : c = d := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_c_eq_of_eq hp0 hp1 k h

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_le_iff_c_le (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ≤ (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ↔ c ≤ d := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_le_iff_c_le hp0 hp1 k c d
