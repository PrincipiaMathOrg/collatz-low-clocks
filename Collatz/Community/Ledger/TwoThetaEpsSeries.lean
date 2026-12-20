import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsCauchy

/- Companion to TwoThetaEpsCauchy: infinite geometric
series (summability and tsum value) for the two-theta eps
product, a068 Below consumer. Arithmetic only;
cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-18, submit only after Cauchy lands. -/

theorem geom_hasSum {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    HasSum (fun n : ℕ => p ^ n) (1 - p)⁻¹ :=
  hasSum_geometric_of_lt_one hp0.le hp1

theorem geom_summable {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    Summable (fun n : ℕ => p ^ n) :=
  (geom_hasSum hp0 hp1).summable

theorem geom_tsum_eq {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∑' n : ℕ, p ^ n = (1 - p)⁻¹ :=
  (geom_hasSum hp0 hp1).tsum_eq

theorem prod_geom_summable {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) :
    Summable (fun n : ℕ => (a * b) ^ n) := by
  apply geom_summable _ _
  · exact mul_pos ha0 hb0
  · calc a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb0
      _ = b := one_mul b
      _ < 1 := hb1

theorem prod_geom_tsum_eq {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) :
    ∑' n : ℕ, (a * b) ^ n = (1 - a * b)⁻¹ := by
  apply geom_tsum_eq _ _
  · exact mul_pos ha0 hb0
  · calc a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb0
      _ = b := one_mul b
      _ < 1 := hb1

theorem factor_eps_43_prod_geom_summable :
    Summable (fun n : ℕ =>
      (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ n) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact prod_geom_summable ha0 ha1 hd0 hd1

theorem factor_eps_116_prod_geom_summable :
    Summable (fun n : ℕ =>
      (fAEps (11 / 6) (35 / 4)
        * fDEps (11 / 6) (35 / 4)) ^ n) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact prod_geom_summable ha0 ha1 hd0 hd1

theorem factor_eps_43_prod_geom_tsum_eq :
    ∑' n : ℕ, (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ n
      = (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5)⁻¹ := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact prod_geom_tsum_eq ha0 ha1 hd0 hd1

theorem factor_eps_116_prod_geom_tsum_eq :
    ∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
        * fDEps (11 / 6) (35 / 4)) ^ n
      = (1 - fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4))⁻¹ := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact prod_geom_tsum_eq ha0 ha1 hd0 hd1
