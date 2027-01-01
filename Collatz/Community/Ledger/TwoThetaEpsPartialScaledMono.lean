import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledBounds

/- Scaled shifted tsum monotonicity in the constant and
antitonicity in the shift, generic and both thetas, a068
Below consumer. Arithmetic only; cylinder/delta/Below/cap
NOT claimed. Draft lean-e 2026-12-19, do-not-submit until
PartialScaledBounds lands. -/

theorem geom_partial_shift_scaled_tsum_mono_const
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {c d : ℝ} (hcd : c ≤ d) :
    ∑' n : ℕ, c * p ^ (n + k)
      ≤ ∑' n : ℕ, d * p ^ (n + k) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d]
  exact mul_le_mul_of_nonneg_right hcd
    (mul_nonneg (pow_nonneg hp0.le k)
      (inv_nonneg.mpr (by linarith)))

theorem geom_partial_shift_scaled_tsum_strictMono_const
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {c d : ℝ} (hcd : c < d) :
    ∑' n : ℕ, c * p ^ (n + k)
      < ∑' n : ℕ, d * p ^ (n + k) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d]
  exact mul_lt_mul_of_pos_right hcd
    (mul_pos (pow_pos hp0 k) (inv_pos.mpr (by linarith)))

theorem geom_partial_shift_scaled_tsum_succ_le
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    ∑' n : ℕ, c * p ^ (n + (k + 1))
      ≤ ∑' n : ℕ, c * p ^ (n + k) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 (k + 1) c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  have hpow : p ^ (k + 1) ≤ p ^ k := by
    rw [pow_succ]
    have h : p ^ k * p ≤ p ^ k * 1 :=
      mul_le_mul_of_nonneg_left hp1.le
        (pow_nonneg hp0.le k)
    simpa using h
  have h : p ^ (k + 1) * (1 - p)⁻¹
      ≤ p ^ k * (1 - p)⁻¹ :=
    mul_le_mul_of_nonneg_right hpow
      (inv_nonneg.mpr (by linarith))
  exact mul_le_mul_of_nonneg_left h hc

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_mono_const
    (k : ℕ) {c d : ℝ} (hcd : c ≤ d) :
    ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) ≤ ∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_mono_const hp0 hp1 k hcd

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_strictMono_const
    (k : ℕ) {c d : ℝ} (hcd : c < d) :
    ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) < ∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_strictMono_const hp0 hp1 k hcd

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_succ_le
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + (k + 1)) ≤ ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_succ_le hp0 hp1 k hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_mono_const
    (k : ℕ) {c d : ℝ} (hcd : c ≤ d) :
    ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k) ≤ ∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_mono_const hp0 hp1 k hcd

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_strictMono_const
    (k : ℕ) {c d : ℝ} (hcd : c < d) :
    ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k) < ∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_strictMono_const hp0 hp1 k hcd

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_succ_le
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + (k + 1)) ≤ ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_succ_le hp0 hp1 k hc
