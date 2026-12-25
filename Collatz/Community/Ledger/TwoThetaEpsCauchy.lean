import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsTail

/- Companion to TwoThetaEpsTail: partial-sum difference
(Cauchy) bounds for the two-theta eps product, a068 Below
consumer. Arithmetic only; Below/cap NOT claimed.
Draft lean-e 2026-12-18, submit only after Tail lands. -/

theorem geom_partial_diff_lt {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (N n : ℕ) :
    (∑ i ∈ Finset.range (N + n), p ^ i)
      - ∑ i ∈ Finset.range N, p ^ i
      < p ^ N / (1 - p) := by
  rw [Finset.sum_range_add]
  have h := geom_shift_partial_lt hp0 hp1 N n
  linarith

theorem prod_geom_partial_diff_lt {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (N n : ℕ) :
    (∑ i ∈ Finset.range (N + n), (a * b) ^ i)
      - ∑ i ∈ Finset.range N, (a * b) ^ i
      < (a * b) ^ N / (1 - a * b) := by
  apply geom_partial_diff_lt _ _ N n
  · exact mul_pos ha0 hb0
  · calc a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb0
      _ = b := one_mul b
      _ < 1 := hb1

theorem factor_eps_43_prod_geom_partial_diff_lt
    (N n : ℕ) :
    (∑ i ∈ Finset.range (N + n),
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ i)
      - ∑ i ∈ Finset.range N,
          (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ i
      < (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ N
        / (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact prod_geom_partial_diff_lt ha0 ha1 hd0 hd1 N n

theorem factor_eps_116_prod_geom_partial_diff_lt
    (N n : ℕ) :
    (∑ i ∈ Finset.range (N + n),
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ i)
      - ∑ i ∈ Finset.range N,
          (fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4)) ^ i
      < (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ N
        / (1 - fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact prod_geom_partial_diff_lt ha0 ha1 hd0 hd1 N n

theorem prod_geom_partial_diff_eventually_lt
    {a b ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ,
      (∑ i ∈ Finset.range (N + n), (a * b) ^ i)
        - ∑ i ∈ Finset.range N, (a * b) ^ i < ε := by
  obtain ⟨N, hN⟩ :=
    prod_geom_tail_eventually_lt ha0 ha1 hb0 hb1 hε
  refine ⟨N, fun n => ?_⟩
  rw [Finset.sum_range_add]
  have h := hN n
  linarith

theorem factor_eps_43_prod_geom_partial_diff_eventually_lt
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ,
      (∑ i ∈ Finset.range (N + n),
          (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ i)
        - ∑ i ∈ Finset.range N,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ i
        < ε := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact prod_geom_partial_diff_eventually_lt
    ha0 ha1 hd0 hd1 hε

theorem factor_eps_116_prod_geom_partial_diff_eventually_lt
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ,
      (∑ i ∈ Finset.range (N + n),
          (fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4)) ^ i)
        - ∑ i ∈ Finset.range N,
            (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ i
        < ε := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact prod_geom_partial_diff_eventually_lt
    ha0 ha1 hd0 hd1 hε

theorem prod_geom_partial_mono {a b : ℝ}
    (ha0 : 0 < a) (hb0 : 0 < b) (N : ℕ) :
    ∑ i ∈ Finset.range N, (a * b) ^ i
      ≤ ∑ i ∈ Finset.range (N + 1), (a * b) ^ i := by
  rw [Finset.sum_range_succ]
  have hpos : (0 : ℝ) < (a * b) ^ N :=
    pow_pos (mul_pos ha0 hb0) N
  linarith
