import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledStrict

/- Scaled shifted tsum head-tail difference, successor
scaling, ratio, and shift tendsto zero, generic and both
thetas, a068 Below consumer. Arithmetic only;
cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until PartialScaledStrict lands. -/

theorem geom_partial_shift_scaled_tsum_sub_succ
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (c : ℝ) :
    (∑' n : ℕ, c * p ^ (n + k))
      - (∑' n : ℕ, c * p ^ (n + (k + 1))) = c * p ^ k := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 (k + 1) c]
  have h1p : (1 - p) ≠ 0 := by linarith
  have hfactor : (1 - p)⁻¹ - p * (1 - p)⁻¹ = 1 := by
    calc (1 - p)⁻¹ - p * (1 - p)⁻¹
        = (1 - p) * (1 - p)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ h1p
  rw [pow_succ]
  have hring : c * (p ^ k * (1 - p)⁻¹)
        - c * (p ^ k * p * (1 - p)⁻¹)
      = c * p ^ k * ((1 - p)⁻¹ - p * (1 - p)⁻¹) := by ring
  rw [hring, hfactor, mul_one]

theorem geom_partial_shift_scaled_tsum_succ_eq_mul
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (c : ℝ) :
    (∑' n : ℕ, c * p ^ (n + (k + 1)))
      = p * (∑' n : ℕ, c * p ^ (n + k)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 (k + 1) c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c, pow_succ]
  ring

theorem geom_partial_shift_scaled_tsum_succ_div
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, c * p ^ (n + (k + 1)))
      / (∑' n : ℕ, c * p ^ (n + k)) = p := by
  rw [geom_partial_shift_scaled_tsum_succ_eq_mul hp0 hp1 k c]
  have hpos : 0 < ∑' n : ℕ, c * p ^ (n + k) :=
    geom_partial_shift_scaled_tsum_pos hp0 hp1 k hc
  rw [mul_comm p _, mul_div_cancel_left₀ _ hpos.ne']

theorem geom_partial_shift_scaled_tsum_tendsto_zero
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : ℝ) :
    Filter.Tendsto (fun k : ℕ => ∑' n : ℕ, c * p ^ (n + k))
      Filter.atTop (nhds 0) := by
  have hfun : (fun k : ℕ => ∑' n : ℕ, c * p ^ (n + k))
      = fun k : ℕ => (c * (1 - p)⁻¹) * p ^ k := by
    funext k
    rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k c]
    ring
  rw [hfun]
  simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).const_mul
      (c * (1 - p)⁻¹)

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_sub_succ
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) - (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + (k + 1))) = c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sub_succ hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_succ_eq_mul
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + (k + 1))) = (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) * (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_succ_eq_mul hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_tendsto_zero
    (c : ℝ) :
    Filter.Tendsto (fun k : ℕ => ∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) Filter.atTop (nhds 0) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_tendsto_zero hp0 hp1 c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_sub_succ
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) - (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + (k + 1))) = c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ k := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_sub_succ hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_succ_eq_mul
    (k : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + (k + 1))) = (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) * (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_succ_eq_mul hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_tendsto_zero
    (c : ℝ) :
    Filter.Tendsto (fun k : ℕ => ∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) Filter.atTop (nhds 0) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_tendsto_zero hp0 hp1 c
