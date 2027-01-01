import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledAbs

/- Scaled shifted tsum shift-ratio identities: shifting the
tail by m multiplies it by p^m, with ratio, reciprocal-ratio
and absolute forms, generic and both thetas (theta succ_div
fills the gap left by PartialScaledDecay, which landed only
the generic succ_div), a068 Below consumer. Arithmetic only;
cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until PartialScaledAbs lands. -/

theorem geom_partial_shift_scaled_tsum_add_shift_eq_mul
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k m : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * p ^ (n + (k + m)))
      = p ^ m * (∑' n : ℕ, c * p ^ (n + k)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 (k + m) c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c, pow_add]
  ring

theorem geom_partial_shift_scaled_tsum_add_shift_div
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k m : ℕ)
    {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, c * p ^ (n + (k + m)))
      / (∑' n : ℕ, c * p ^ (n + k)) = p ^ m := by
  rw [geom_partial_shift_scaled_tsum_add_shift_eq_mul hp0 hp1 k m c]
  have hpos : 0 < ∑' n : ℕ, c * p ^ (n + k) :=
    geom_partial_shift_scaled_tsum_pos hp0 hp1 k hc
  rw [mul_comm (p ^ m) _, mul_div_cancel_left₀ _ hpos.ne']

theorem geom_partial_shift_scaled_tsum_div_add_shift
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k m : ℕ)
    {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, c * p ^ (n + k))
      / (∑' n : ℕ, c * p ^ (n + (k + m))) = (p ^ m)⁻¹ := by
  rw [geom_partial_shift_scaled_tsum_add_shift_eq_mul hp0 hp1 k m c]
  have hpos : 0 < ∑' n : ℕ, c * p ^ (n + k) :=
    geom_partial_shift_scaled_tsum_pos hp0 hp1 k hc
  rw [mul_comm (p ^ m) _, div_mul_eq_div_div,
    div_self hpos.ne', one_div]

theorem geom_partial_shift_scaled_tsum_abs_add_shift_eq_mul
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k m : ℕ) (c : ℝ) :
    |∑' n : ℕ, c * p ^ (n + (k + m))|
      = p ^ m * |∑' n : ℕ, c * p ^ (n + k)| := by
  rw [geom_partial_shift_scaled_tsum_add_shift_eq_mul hp0 hp1 k m c,
    abs_mul, abs_of_pos (pow_pos hp0 m)]

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_add_shift_eq_mul
    (k m : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + (k + m)))
      = (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ m
        * (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_add_shift_eq_mul hp0 hp1 k m c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_add_shift_div
    (k m : ℕ) {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + (k + m)))
      / (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
      = (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ m := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_add_shift_div hp0 hp1 k m hc

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_abs_add_shift_eq_mul
    (k m : ℕ) (c : ℝ) :
    |∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + (k + m))|
      = (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ m
        * |∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)| := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_abs_add_shift_eq_mul hp0 hp1 k m c

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_succ_div
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + (k + 1)))
      / (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
      = fAEps (4 / 3) 5 * fDEps (4 / 3) 5 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_succ_div hp0 hp1 k hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_add_shift_eq_mul
    (k m : ℕ) (c : ℝ) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + (k + m)))
      = (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ m
        * (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_add_shift_eq_mul hp0 hp1 k m c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_add_shift_div
    (k m : ℕ) {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + (k + m)))
      / (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))
      = (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ m := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_add_shift_div hp0 hp1 k m hc

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_abs_add_shift_eq_mul
    (k m : ℕ) (c : ℝ) :
    |∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + (k + m))|
      = (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ m
        * |∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)| := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_abs_add_shift_eq_mul hp0 hp1 k m c

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_succ_div
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + (k + 1)))
      / (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))
      = fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_succ_div hp0 hp1 k hc
