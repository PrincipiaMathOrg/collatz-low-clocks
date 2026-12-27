import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledProd

/- Scaled shifted tsum division: division by a constant,
reciprocal, ratio of two constants' tails, and self-ratio,
generic and both thetas, a068 Below consumer. Arithmetic
only; cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until PartialScaledProd lands. -/

theorem geom_partial_shift_scaled_tsum_div_const_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k)) / d
      = (c / d) * (p ^ k * (1 - p)⁻¹) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  ring

theorem geom_partial_shift_scaled_tsum_inv_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k))⁻¹
      = c⁻¹ * (p ^ k * (1 - p)⁻¹)⁻¹ := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    mul_inv_rev, mul_comm]

theorem geom_partial_shift_scaled_tsum_div_const_tails
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (c : ℝ) {d : ℝ} (hd : d ≠ 0) :
    (∑' n : ℕ, c * p ^ (n + k))
        / (∑' n : ℕ, d * p ^ (n + k)) = c / d := by
  have hX : p ^ k * (1 - p)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero k hp0.ne')
      (inv_ne_zero (sub_ne_zero.mpr (ne_of_gt hp1)))
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d,
    div_eq_iff (mul_ne_zero hd hX)]
  calc c * (p ^ k * (1 - p)⁻¹)
      = (c / d * d) * (p ^ k * (1 - p)⁻¹) := by
        rw [div_mul_cancel₀ c hd]
    _ = c / d * (d * (p ^ k * (1 - p)⁻¹)) := by ring

theorem geom_partial_shift_scaled_tsum_div_self
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {c : ℝ} (hc : c ≠ 0) :
    (∑' n : ℕ, c * p ^ (n + k))
        / (∑' n : ℕ, c * p ^ (n + k)) = 1 :=
  div_self (geom_partial_shift_scaled_tsum_ne_zero hp0 hp1 k hc)

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_div_const_eq
    (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) / d = (c / d) * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_div_const_eq hp0 hp1 k c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_inv_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))⁻¹ = c⁻¹ * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹)⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_inv_eq hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_div_const_tails
    (k : ℕ) (c : ℝ) {d : ℝ} (hd : d ≠ 0) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) / (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = c / d := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_div_const_tails hp0 hp1 k c hd

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_div_self
    (k : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) / (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = 1 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_div_self hp0 hp1 k hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_div_const_eq
    (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) / d = (c / d) * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_div_const_eq hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_inv_eq
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))⁻¹ = c⁻¹ * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹)⁻¹ := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_inv_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_div_const_tails
    (k : ℕ) (c : ℝ) {d : ℝ} (hd : d ≠ 0) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) / (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = c / d := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_div_const_tails hp0 hp1 k c hd

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_div_self
    (k : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) / (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = 1 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_div_self hp0 hp1 k hc
