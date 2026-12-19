import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialShift

/- Closed form for finite shifted partial sums,
both thetas, a068 Below consumer. Arithmetic only;
cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until PartialShift lands. -/

theorem geom_partial_closed {p : ℝ} (hp1 : p ≠ 1)
    (N : ℕ) :
    ∑ n ∈ Finset.range N, p ^ n
      = (1 - p ^ N) / (1 - p) := by
  rw [geom_sum_eq hp1,
    div_eq_div_iff (sub_ne_zero_of_ne hp1)
      (sub_ne_zero_of_ne (Ne.symm hp1))]
  ring

theorem geom_partial_shift_closed {p : ℝ}
    (hp1 : p ≠ 1) (N k : ℕ) :
    ∑ n ∈ Finset.range N, p ^ (n + k)
      = p ^ k * (1 - p ^ N) / (1 - p) := by
  rw [geom_partial_shift_eq, geom_partial_closed hp1]
  ring

theorem geom_partial_shift_closed_pos {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {N : ℕ} (hN : 0 < N)
    (k : ℕ) :
    0 < p ^ k * (1 - p ^ N) / (1 - p) :=
  div_pos
    (mul_pos (pow_pos hp0 k)
      (sub_pos.mpr
        (pow_lt_one₀ hp0.le hp1 hN.ne')))
    (by linarith)

theorem geom_partial_shift_closed_lt {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (N k : ℕ) :
    p ^ k * (1 - p ^ N) / (1 - p) < p ^ k / (1 - p) := by
  rw [← geom_partial_shift_closed hp1.ne N k,
    ← geom_tsum_shift_eq hp0 hp1 k]
  exact geom_partial_shift_lt_tsum hp0 hp1 N k

theorem factor_eps_43_prod_geom_partial_shift_closed
    (N k : ℕ) :
    ∑ n ∈ Finset.range N,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      = (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k
        * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ N)
        / (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_closed hp1.ne N k

theorem factor_eps_116_prod_geom_partial_shift_closed
    (N k : ℕ) :
    ∑ n ∈ Finset.range N,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      = (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ k
        * (1 - (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ N)
        / (1 - fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_closed hp1.ne N k

theorem factor_eps_43_prod_geom_partial_shift_closed_lt
    (N k : ℕ) :
    (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k
        * (1 - (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ N)
        / (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5)
      < (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k
        / (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_closed_lt hp0 hp1 N k

theorem factor_eps_116_prod_geom_partial_shift_closed_lt
    (N k : ℕ) :
    (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ k
        * (1 - (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ N)
        / (1 - fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4))
      < (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ k
        / (1 - fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_closed_lt hp0 hp1 N k
