import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialSummableScaled

/- Scaled shifted tsum sign and two-sided bounds,
generic and both thetas, a068 Below consumer. Arithmetic
only; cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until PartialSummableScaled lands. -/

theorem geom_partial_shift_scaled_tsum_nonneg
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ ∑' n : ℕ, c * p ^ (n + k) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  exact mul_nonneg hc
    (mul_nonneg (pow_nonneg hp0.le k)
      (inv_nonneg.mpr (by linarith)))

theorem geom_partial_shift_scaled_tsum_pos
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {c : ℝ} (hc : 0 < c) :
    0 < ∑' n : ℕ, c * p ^ (n + k) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  exact mul_pos hc
    (mul_pos (pow_pos hp0 k) (inv_pos.mpr (by linarith)))

theorem geom_partial_shift_scaled_tsum_le
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    ∑' n : ℕ, c * p ^ (n + k) ≤ c * (1 - p)⁻¹ := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  have hinv : (0 : ℝ) ≤ (1 - p)⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have h : p ^ k * (1 - p)⁻¹ ≤ (1 - p)⁻¹ := by
    have hmul : p ^ k * (1 - p)⁻¹ ≤ 1 * (1 - p)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (pow_le_one₀ hp0.le hp1.le) hinv
    simpa using hmul
  exact mul_le_mul_of_nonneg_left h hc

theorem geom_partial_shift_scaled_le_tsum
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    c * p ^ k ≤ ∑' n : ℕ, c * p ^ (n + k) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  have h1 : (1 : ℝ) ≤ (1 - p)⁻¹ := by
    rw [← one_div]
    exact (one_le_div (by linarith)).mpr (by linarith)
  calc c * p ^ k = (c * p ^ k) * 1 := by ring
    _ ≤ (c * p ^ k) * (1 - p)⁻¹ :=
        mul_le_mul_of_nonneg_left h1
          (mul_nonneg hc (pow_nonneg hp0.le k))
    _ = c * (p ^ k * (1 - p)⁻¹) := by ring

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_nonneg
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_nonneg hp0 hp1 k hc

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_pos
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_pos hp0 hp1 k hc

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_le
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) ≤ c * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_le hp0 hp1 k hc

theorem factor_eps_43_prod_geom_partial_shift_scaled_le_tsum
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k ≤ ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_le_tsum hp0 hp1 k hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_nonneg
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_nonneg hp0 hp1 k hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_pos
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_pos hp0 hp1 k hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_le
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k) ≤ c * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_le hp0 hp1 k hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_le_tsum
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k ≤ ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_le_tsum hp0 hp1 k hc
