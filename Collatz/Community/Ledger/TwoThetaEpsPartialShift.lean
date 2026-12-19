import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsTsumShiftStrictFactor

/- Finite shifted partial sums identified with the
shifted tsum tail, both thetas, a068 Below consumer:
finite truncation of the eps-factor tail equals the
full shifted tsum minus the further-shifted tail.
Arithmetic only; cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-19. -/

theorem geom_partial_shift_eq {p : ℝ} (N k : ℕ) :
    ∑ n ∈ Finset.range N, p ^ (n + k)
      = p ^ k * ∑ n ∈ Finset.range N, p ^ n := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [pow_add, mul_comm]

theorem geom_partial_shift_add_tsum {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (N k : ℕ) :
    (∑ n ∈ Finset.range N, p ^ (n + k))
        + ∑' n : ℕ, p ^ (n + (k + N))
      = ∑' n : ℕ, p ^ (n + k) := by
  have h1 : (1 : ℝ) - p ≠ 0 :=
    (sub_pos.mpr (by linarith)).ne'
  have h2 : p - 1 ≠ 0 := (sub_neg.mpr hp1).ne
  rw [geom_partial_shift_eq, geom_sum_eq hp1.ne,
    geom_tsum_shift_eq hp0 hp1,
    geom_tsum_shift_eq hp0 hp1]
  field_simp
  ring

theorem geom_partial_shift_lt_tsum {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (N k : ℕ) :
    ∑ n ∈ Finset.range N, p ^ (n + k)
      < ∑' n : ℕ, p ^ (n + k) := by
  have hadd := geom_partial_shift_add_tsum hp0 hp1 N k
  have hpos := geom_tsum_shift_pos hp0 hp1 (k + N)
  linarith

theorem geom_partial_shift_le_tsum {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (N k : ℕ) :
    ∑ n ∈ Finset.range N, p ^ (n + k)
      ≤ ∑' n : ℕ, p ^ (n + k) :=
  le_of_lt (geom_partial_shift_lt_tsum hp0 hp1 N k)

theorem factor_eps_43_prod_geom_partial_shift_le_tsum
    (N k : ℕ) :
    ∑ n ∈ Finset.range N,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      ≤ ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_le_tsum hp0 hp1 N k

theorem factor_eps_116_prod_geom_partial_shift_le_tsum
    (N k : ℕ) :
    ∑ n ∈ Finset.range N,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      ≤ ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_le_tsum hp0 hp1 N k

theorem factor_eps_43_prod_geom_partial_shift_add_tsum
    (N k : ℕ) :
    (∑ n ∈ Finset.range N,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
      + ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5)
          ^ (n + (k + N))
      = ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_add_tsum hp0 hp1 N k

theorem factor_eps_116_prod_geom_partial_shift_add_tsum
    (N k : ℕ) :
    (∑ n ∈ Finset.range N,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k))
      + ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + (k + N))
      = ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_add_tsum hp0 hp1 N k
