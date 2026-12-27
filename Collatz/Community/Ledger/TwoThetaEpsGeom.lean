import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsProduct

/- Companion to TwoThetaEpsProduct (lean-141565a9e360):
geometric-series and eventual-smallness packaging of the
two-theta eps product for the a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-18, submit only after 1415 lands. -/

theorem geom_partial_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) :
    ∑ i ∈ Finset.range n, p ^ i < 1 / (1 - p) := by
  have hne : p ≠ 1 := ne_of_lt hp1
  have h1p : (0 : ℝ) < 1 - p := by linarith
  have hpow : (0 : ℝ) < p ^ n := pow_pos hp0 n
  have h : (p ^ n - 1) / (p - 1) = (1 - p ^ n) / (1 - p) := by
    rw [div_eq_div_iff (by linarith : p - 1 ≠ 0)
      (ne_of_gt h1p)]
    ring
  rw [geom_sum_eq hne, h, div_lt_iff₀ h1p]
  have hmul : (1 : ℝ) / (1 - p) * (1 - p) = 1 := by
    field_simp
  rw [hmul]
  linarith

theorem prod_geom_partial_lt {a b : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, (a * b) ^ i
      < 1 / (1 - a * b) := by
  apply geom_partial_lt _ _ n
  · exact mul_pos ha0 hb0
  · calc a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb0
      _ = b := one_mul b
      _ < 1 := hb1

theorem factor_eps_43_prod_geom_partial_lt (n : ℕ) :
    ∑ i ∈ Finset.range n,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ i
      < 1 / (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact prod_geom_partial_lt ha0 ha1 hd0 hd1 n

theorem factor_eps_116_prod_geom_partial_lt (n : ℕ) :
    ∑ i ∈ Finset.range n,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ i
      < 1 / (1 - fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact prod_geom_partial_lt ha0 ha1 hd0 hd1 n

theorem prod_pow_succ_lt {a b : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (n : ℕ) :
    (a * b) ^ (n + 1) < (a * b) ^ n := by
  have h0 : 0 < a * b := mul_pos ha0 hb0
  have h1 : a * b < 1 := by
    calc a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb0
      _ = b := one_mul b
      _ < 1 := hb1
  rw [pow_succ']
  exact mul_lt_of_lt_one_left (pow_pos h0 n) h1

theorem prod_pow_eventually_lt {a b ε : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) :
    ∃ N : ℕ, (a * b) ^ N < ε := by
  have h := prod_pow_tendsto_zero ha0 ha1 hb0 hb1
  have hev := h.eventually (Iio_mem_nhds hε)
  exact hev.exists

theorem factor_eps_43_prod_pow_eventually_lt
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ N
      < ε := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact prod_pow_eventually_lt ha0 ha1 hd0 hd1 hε

theorem factor_eps_116_prod_pow_eventually_lt
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (fAEps (11 / 6) (35 / 4)
        * fDEps (11 / 6) (35 / 4)) ^ N < ε := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact prod_pow_eventually_lt ha0 ha1 hd0 hd1 hε
