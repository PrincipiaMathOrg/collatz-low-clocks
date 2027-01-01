import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialCauchy

/- Shifted geometric summability, HasSum and tsum value,
generic and both thetas, a068 Below consumer. Arithmetic
only; cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until PartialCauchy lands. -/

theorem geom_partial_shift_hasSum
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    HasSum (fun n : ℕ => p ^ (n + k))
      (p ^ k * (1 - p)⁻¹) := by
  have h := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left
    (p ^ k)
  have heq : (fun n : ℕ => p ^ (n + k))
      = fun n : ℕ => p ^ k * p ^ n := by
    funext n
    rw [pow_add]
    ring
  rw [heq]
  exact h

theorem geom_partial_shift_summable
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    Summable (fun n : ℕ => p ^ (n + k)) :=
  (geom_partial_shift_hasSum hp0 hp1 k).summable

theorem geom_partial_shift_tsum_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    ∑' n : ℕ, p ^ (n + k) = p ^ k * (1 - p)⁻¹ :=
  (geom_partial_shift_hasSum hp0 hp1 k).tsum_eq

theorem factor_eps_43_prod_geom_partial_shift_hasSum
    (k : ℕ) :
    HasSum (fun n : ℕ =>
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
      ((fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k
        * (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5)⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_hasSum hp0 hp1 k

theorem factor_eps_116_prod_geom_partial_shift_hasSum
    (k : ℕ) :
    HasSum (fun n : ℕ =>
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k))
      ((fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ k
        * (1 - fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4))⁻¹) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_hasSum hp0 hp1 k

theorem factor_eps_43_prod_geom_partial_shift_summable
    (k : ℕ) :
    Summable (fun n : ℕ =>
      (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) :=
  (factor_eps_43_prod_geom_partial_shift_hasSum k).summable

theorem factor_eps_116_prod_geom_partial_shift_summable
    (k : ℕ) :
    Summable (fun n : ℕ =>
      (fAEps (11 / 6) (35 / 4)
        * fDEps (11 / 6) (35 / 4)) ^ (n + k)) :=
  (factor_eps_116_prod_geom_partial_shift_hasSum k).summable

theorem factor_eps_43_prod_geom_partial_shift_tsum_eq
    (k : ℕ) :
    ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      = (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k
        * (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5)⁻¹ :=
  (factor_eps_43_prod_geom_partial_shift_hasSum k).tsum_eq

theorem factor_eps_116_prod_geom_partial_shift_tsum_eq
    (k : ℕ) :
    ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      = (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ k
        * (1 - fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4))⁻¹ :=
  (factor_eps_116_prod_geom_partial_shift_hasSum k).tsum_eq
