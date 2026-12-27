import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledSqrt

/- Scaled shifted tsum exp/log: exp closed form, exp of tail
plus constant, log closed form, exp-log recovery (c > 0),
generic and both thetas, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed. -/

theorem geom_partial_shift_scaled_tsum_exp_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    Real.exp (∑' n : ℕ, c * p ^ (n + k)) = Real.exp (c * (p ^ k * (1 - p)⁻¹)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]

theorem geom_partial_shift_scaled_tsum_exp_add_const_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    Real.exp ((∑' n : ℕ, c * p ^ (n + k)) + d) = Real.exp (c * (p ^ k * (1 - p)⁻¹)) * Real.exp d := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c, Real.exp_add]

theorem geom_partial_shift_scaled_tsum_log_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    Real.log (∑' n : ℕ, c * p ^ (n + k)) = Real.log (c * (p ^ k * (1 - p)⁻¹)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]

theorem geom_partial_shift_scaled_tsum_exp_log_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Real.exp (Real.log (∑' n : ℕ, c * p ^ (n + k))) = c * (p ^ k * (1 - p)⁻¹) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
  apply Real.exp_log
  positivity

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_exp_eq
    (k : ℕ) (c : ℝ) :
    Real.exp (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = Real.exp (c * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_exp_eq hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_exp_add_const_eq
    (k : ℕ) (c d : ℝ) :
    Real.exp ((∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) + d) = Real.exp (c * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹)) * Real.exp d := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_exp_add_const_eq hp0 hp1 k c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_log_eq
    (k : ℕ) (c : ℝ) :
    Real.log (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) = Real.log (c * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_log_eq hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_exp_log_eq
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Real.exp (Real.log (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))) = c * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_exp_log_eq hp0 hp1 k hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_exp_eq
    (k : ℕ) (c : ℝ) :
    Real.exp (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = Real.exp (c * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_exp_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_exp_add_const_eq
    (k : ℕ) (c d : ℝ) :
    Real.exp ((∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) + d) = Real.exp (c * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹)) * Real.exp d := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_exp_add_const_eq hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_log_eq
    (k : ℕ) (c : ℝ) :
    Real.log (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) = Real.log (c * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_log_eq hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_exp_log_eq
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Real.exp (Real.log (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))) = c * ((fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k * (1 - (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_exp_log_eq hp0 hp1 k hc
