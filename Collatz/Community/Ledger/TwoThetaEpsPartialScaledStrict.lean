import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledMono

/- Scaled shifted tsum strict shift decrease, shift
antitonicity (weak and strict), and strict upper bound for
positive shift, generic and both thetas, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-19, do-not-submit until
PartialScaledMono lands. -/

theorem geom_partial_shift_scaled_tsum_succ_lt
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, c * p ^ (n + (k + 1))
      < ∑' n : ℕ, c * p ^ (n + k) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 (k + 1) c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  have hpow : p ^ (k + 1) < p ^ k := by
    rw [pow_succ]
    have h : p ^ k * p < p ^ k * 1 :=
      mul_lt_mul_of_pos_left hp1 (pow_pos hp0 k)
    simpa using h
  have h : p ^ (k + 1) * (1 - p)⁻¹
      < p ^ k * (1 - p)⁻¹ :=
    mul_lt_mul_of_pos_right hpow (inv_pos.mpr (by linarith))
  exact mul_lt_mul_of_pos_left h hc

theorem geom_partial_shift_scaled_tsum_antitone_shift
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k l : ℕ}
    (hkl : k ≤ l) {c : ℝ} (hc : 0 ≤ c) :
    ∑' n : ℕ, c * p ^ (n + l)
      ≤ ∑' n : ℕ, c * p ^ (n + k) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 l c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  show c * (p ^ (k + d) * (1 - p)⁻¹) ≤ c * (p ^ k * (1 - p)⁻¹)
  have hpow : p ^ (k + d) ≤ p ^ k := by
    rw [pow_add]
    have h : p ^ k * p ^ d ≤ p ^ k * 1 :=
      mul_le_mul_of_nonneg_left
        (pow_le_one₀ hp0.le hp1.le) (pow_nonneg hp0.le k)
    simpa using h
  have h : p ^ (k + d) * (1 - p)⁻¹
      ≤ p ^ k * (1 - p)⁻¹ :=
    mul_le_mul_of_nonneg_right hpow
      (inv_nonneg.mpr (by linarith))
  exact mul_le_mul_of_nonneg_left h hc

theorem geom_partial_shift_scaled_tsum_strictAntitone_shift
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k l : ℕ}
    (hkl : k < l) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, c * p ^ (n + l)
      < ∑' n : ℕ, c * p ^ (n + k) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 l c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkl
  show c * (p ^ (k + (d + 1)) * (1 - p)⁻¹) < c * (p ^ k * (1 - p)⁻¹)
  have hpow : p ^ (k + (d + 1)) < p ^ k := by
    rw [pow_add]
    have hlt : p ^ (d + 1) < 1 :=
      pow_lt_one₀ hp0.le hp1 (Nat.succ_ne_zero d)
    have h : p ^ k * p ^ (d + 1) < p ^ k * 1 :=
      mul_lt_mul_of_pos_left hlt (pow_pos hp0 k)
    simpa using h
  have h : p ^ (k + (d + 1)) * (1 - p)⁻¹
      < p ^ k * (1 - p)⁻¹ :=
    mul_lt_mul_of_pos_right hpow (inv_pos.mpr (by linarith))
  exact mul_lt_mul_of_pos_left h hc

theorem geom_partial_shift_scaled_tsum_lt_upper
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ}
    (hk : 0 < k) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, c * p ^ (n + k) < c * (1 - p)⁻¹ := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  have hpow : p ^ k < 1 :=
    pow_lt_one₀ hp0.le hp1 (Nat.pos_iff_ne_zero.mp hk)
  have h : p ^ k * (1 - p)⁻¹ < (1 - p)⁻¹ := by
    have hmul : p ^ k * (1 - p)⁻¹ < 1 * (1 - p)⁻¹ :=
      mul_lt_mul_of_pos_right hpow
        (inv_pos.mpr (by linarith))
    simpa using hmul
  exact mul_lt_mul_of_pos_left h hc

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_succ_lt
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + (k + 1)) < ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_succ_lt hp0 hp1 k hc

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_antitone_shift
    {k l : ℕ} (hkl : k ≤ l) {c : ℝ} (hc : 0 ≤ c) :
    ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + l) ≤ ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_antitone_shift hp0 hp1 hkl hc

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_strictAntitone_shift
    {k l : ℕ} (hkl : k < l) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + l) < ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_strictAntitone_shift hp0 hp1 hkl hc

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_lt_upper
    {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) < c * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_lt_upper hp0 hp1 hk hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_succ_lt
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + (k + 1)) < ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_succ_lt hp0 hp1 k hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_antitone_shift
    {k l : ℕ} (hkl : k ≤ l) {c : ℝ} (hc : 0 ≤ c) :
    ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + l) ≤ ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_antitone_shift hp0 hp1 hkl hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_strictAntitone_shift
    {k l : ℕ} (hkl : k < l) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + l) < ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_strictAntitone_shift hp0 hp1 hkl hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_lt_upper
    {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k) < c * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_lt_upper hp0 hp1 hk hc
