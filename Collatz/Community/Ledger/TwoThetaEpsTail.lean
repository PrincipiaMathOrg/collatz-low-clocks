import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsGeom

/- Companion to TwoThetaEpsGeom (lean-b88f4d903896 landed
25efe724): shifted geometric tail bounds and eventual tail
smallness for the two-theta eps product, for the a068 Below
consumer. Arithmetic only; cylinder/delta/Below/cap NOT
claimed. Draft lean-e 2026-12-18. -/

theorem geom_shift_partial_lt {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (N n : ℕ) :
    ∑ i ∈ Finset.range n, p ^ (N + i)
      < p ^ N / (1 - p) := by
  have hsum : ∑ i ∈ Finset.range n, p ^ (N + i)
      = p ^ N * ∑ i ∈ Finset.range n, p ^ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [pow_add]
  rw [hsum]
  have h := mul_lt_mul_of_pos_left
    (geom_partial_lt hp0 hp1 n) (pow_pos hp0 N)
  rwa [div_eq_mul_one_div]

theorem prod_geom_shift_partial_lt {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (N n : ℕ) :
    ∑ i ∈ Finset.range n, (a * b) ^ (N + i)
      < (a * b) ^ N / (1 - a * b) := by
  apply geom_shift_partial_lt _ _ N n
  · exact mul_pos ha0 hb0
  · calc a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb0
      _ = b := one_mul b
      _ < 1 := hb1

theorem factor_eps_43_prod_geom_shift_partial_lt
    (N n : ℕ) :
    ∑ i ∈ Finset.range n,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (N + i)
      < (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ N
        / (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact prod_geom_shift_partial_lt ha0 ha1 hd0 hd1 N n

theorem factor_eps_116_prod_geom_shift_partial_lt
    (N n : ℕ) :
    ∑ i ∈ Finset.range n,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (N + i)
      < (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ N
        / (1 - fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact prod_geom_shift_partial_lt ha0 ha1 hd0 hd1 N n

theorem prod_geom_tail_eventually_lt {a b ε : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ,
      ∑ i ∈ Finset.range n, (a * b) ^ (N + i) < ε := by
  have hab1 : a * b < 1 := by
    calc a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb0
      _ = b := one_mul b
      _ < 1 := hb1
  have h1ab : (0 : ℝ) < 1 - a * b := by linarith
  obtain ⟨N, hN⟩ := prod_pow_eventually_lt ha0 ha1 hb0 hb1
    (mul_pos hε h1ab)
  refine ⟨N, fun n => ?_⟩
  have htail := prod_geom_shift_partial_lt ha0 ha1 hb0 hb1
    N n
  have hdiv : (a * b) ^ N / (1 - a * b) < ε := by
    rw [div_lt_iff₀ h1ab]
    calc (a * b) ^ N < ε * (1 - a * b) := hN
      _ = ε * (1 - a * b) := rfl
  exact lt_trans htail hdiv

theorem factor_eps_43_prod_geom_tail_eventually_lt
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ,
      ∑ i ∈ Finset.range n,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (N + i)
        < ε := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact prod_geom_tail_eventually_lt ha0 ha1 hd0 hd1 hε

theorem factor_eps_116_prod_geom_tail_eventually_lt
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ,
      ∑ i ∈ Finset.range n,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (N + i)
        < ε := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact prod_geom_tail_eventually_lt ha0 ha1 hd0 hd1 hε

theorem prod_geom_tail_antitone {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (N n : ℕ) :
    ∑ i ∈ Finset.range n, (a * b) ^ (N + 1 + i)
      < ∑ i ∈ Finset.range n, (a * b) ^ (N + i) + 1 := by
  have h0 : 0 < a * b := mul_pos ha0 hb0
  have hab1 : a * b < 1 := by
    calc a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb0
      _ = b := one_mul b
      _ < 1 := hb1
  have hterm : ∀ i ∈ Finset.range n,
      (a * b) ^ (N + 1 + i) ≤ (a * b) ^ (N + i) := by
    intro i _
    have hsucc : (a * b) ^ (N + 1 + i)
        = (a * b) * (a * b) ^ (N + i) := by
      have hexp : N + 1 + i = (N + i) + 1 := by ring
      rw [hexp, pow_succ']
    rw [hsucc]
    have hpos : (0 : ℝ) < (a * b) ^ (N + i) :=
      pow_pos h0 _
    exact le_of_lt (calc (a * b) * (a * b) ^ (N + i)
        < 1 * (a * b) ^ (N + i) :=
          mul_lt_mul_of_pos_right hab1 hpos
      _ = (a * b) ^ (N + i) := one_mul _)
  have hsum := Finset.sum_le_sum hterm
  linarith
