import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialCauchyScaled

/- Constant-multiple shifted summability and HasSum,
generic and both thetas, a068 Below consumer. Arithmetic
only; cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until PartialCauchyScaled lands. -/

theorem geom_partial_shift_scaled_hasSum
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    HasSum (fun n : ℕ => c * p ^ (n + k))
      (c * (p ^ k * (1 - p)⁻¹)) :=
  (geom_partial_shift_hasSum hp0 hp1 k).mul_left c

theorem geom_partial_shift_scaled_summable
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    Summable (fun n : ℕ => c * p ^ (n + k)) :=
  (geom_partial_shift_scaled_hasSum hp0 hp1 k c).summable

theorem geom_partial_shift_scaled_tsum_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c : ℝ) :
    ∑' n : ℕ, c * p ^ (n + k)
      = c * (p ^ k * (1 - p)⁻¹) :=
  (geom_partial_shift_scaled_hasSum hp0 hp1 k c).tsum_eq

theorem factor_eps_43_prod_geom_partial_shift_scaled_hasSum
    (k : ℕ) (c : ℝ) :
    HasSum (fun n : ℕ =>
        c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
      (c * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k
        * (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5)⁻¹)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_hasSum hp0 hp1 k c

theorem factor_eps_116_prod_geom_partial_shift_scaled_hasSum
    (k : ℕ) (c : ℝ) :
    HasSum (fun n : ℕ =>
        c * (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k))
      (c * ((fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ k
        * (1 - fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4))⁻¹)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_hasSum hp0 hp1 k c

theorem factor_eps_43_prod_geom_partial_shift_scaled_summable
    (k : ℕ) (c : ℝ) :
    Summable (fun n : ℕ =>
      c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) :=
  (factor_eps_43_prod_geom_partial_shift_scaled_hasSum
    k c).summable

theorem factor_eps_116_prod_geom_partial_shift_scaled_summable
    (k : ℕ) (c : ℝ) :
    Summable (fun n : ℕ =>
      c * (fAEps (11 / 6) (35 / 4)
        * fDEps (11 / 6) (35 / 4)) ^ (n + k)) :=
  (factor_eps_116_prod_geom_partial_shift_scaled_hasSum
    k c).summable

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_eq
    (k : ℕ) (c : ℝ) :
    ∑' n : ℕ,
        c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      = c * ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k
        * (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5)⁻¹) :=
  (factor_eps_43_prod_geom_partial_shift_scaled_hasSum
    k c).tsum_eq

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_eq
    (k : ℕ) (c : ℝ) :
    ∑' n : ℕ,
        c * (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      = c * ((fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ k
        * (1 - fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4))⁻¹) :=
  (factor_eps_116_prod_geom_partial_shift_scaled_hasSum
    k c).tsum_eq
