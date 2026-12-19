import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledLinear

/- Scaled shifted tsum absolute value, absolute bound, and
zero/nonzero criteria, generic and both thetas, a068 Below
consumer. Arithmetic only; cylinder/delta/Below/cap NOT
claimed. Draft lean-e 2026-12-19, do-not-submit until
PartialScaledLinear lands. -/

theorem geom_partial_shift_scaled_tsum_abs_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    |∑' n : ℕ, c * p ^ (n + k)|
      = |c| * (p ^ k * (1 - p)⁻¹) := by
  have hpos : (0 : ℝ) < (1 - p)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr hp1)
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    abs_mul, abs_mul, abs_of_pos (pow_pos hp0 k),
    abs_of_pos hpos]

theorem geom_partial_shift_scaled_tsum_abs_le
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    |∑' n : ℕ, c * p ^ (n + k)| ≤ |c| * (1 - p)⁻¹ := by
  rw [geom_partial_shift_scaled_tsum_abs_eq hp0 hp1 k c]
  have hinv : (0 : ℝ) ≤ (1 - p)⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have h : p ^ k * (1 - p)⁻¹ ≤ (1 - p)⁻¹ := by
    have hmul : p ^ k * (1 - p)⁻¹ ≤ 1 * (1 - p)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (pow_le_one₀ hp0.le hp1.le) hinv
    simpa using hmul
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

theorem geom_partial_shift_scaled_tsum_eq_zero
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    (∑' n : ℕ, (0 : ℝ) * p ^ (n + k)) = 0 := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k 0]
  simp

theorem geom_partial_shift_scaled_tsum_ne_zero
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {c : ℝ} (hc : c ≠ 0) :
    (∑' n : ℕ, c * p ^ (n + k)) ≠ 0 := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  exact mul_ne_zero hc
    (mul_ne_zero (pow_ne_zero k hp0.ne')
      (inv_ne_zero (by linarith)))

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_abs_eq
    (k : ℕ) (c : ℝ) :
    |∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)|
      = |c| * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_abs_eq hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_abs_le
    (k : ℕ) (c : ℝ) :
    |∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)| ≤ |c| * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_abs_le hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_eq_zero
    (k : ℕ) :
    (∑' n : ℕ, (0 : ℝ) * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = 0 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_eq_zero hp0 hp1 k

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_ne_zero
    (k : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ≠ 0 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_ne_zero hp0 hp1 k hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_abs_eq
    (k : ℕ) (c : ℝ) :
    |∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)|
      = |c| * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_abs_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_abs_le
    (k : ℕ) (c : ℝ) :
    |∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)| ≤ |c| * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_abs_le hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_eq_zero
    (k : ℕ) :
    (∑' n : ℕ, (0 : ℝ) * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = 0 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_eq_zero hp0 hp1 k

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_ne_zero
    (k : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ≠ 0 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_ne_zero hp0 hp1 k hc
