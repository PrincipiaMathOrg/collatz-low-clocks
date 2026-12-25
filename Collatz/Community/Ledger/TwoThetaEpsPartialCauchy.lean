import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialRemainderScaled

/- Cauchy form of partial-sum convergence: beyond some
index any two partial sums differ by less than epsilon,
generic and both thetas, a068 Below consumer. Arithmetic
only; cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until RemainderScaled lands. -/

theorem geom_partial_shift_cauchy
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M L : ℕ, N ≤ M → N ≤ L →
      |(∑ n ∈ Finset.range M, p ^ (n + k))
          - ∑ n ∈ Finset.range L, p ^ (n + k)| < ε := by
  obtain ⟨N, hN⟩ :=
    geom_partial_shift_partial_eventually_forall_abs_lt
      hp0 hp1 k (half_pos hε)
  refine ⟨N, fun M L hM hL => ?_⟩
  have h1 := hN M hM
  have h2 := hN L hL
  have heq : (∑ n ∈ Finset.range M, p ^ (n + k))
        - ∑ n ∈ Finset.range L, p ^ (n + k)
      = ((∑ n ∈ Finset.range M, p ^ (n + k))
          - ∑' n : ℕ, p ^ (n + k))
        - ((∑ n ∈ Finset.range L, p ^ (n + k))
          - ∑' n : ℕ, p ^ (n + k)) := by ring
  rw [heq]
  calc |((∑ n ∈ Finset.range M, p ^ (n + k))
          - ∑' n : ℕ, p ^ (n + k))
        - ((∑ n ∈ Finset.range L, p ^ (n + k))
          - ∑' n : ℕ, p ^ (n + k))|
      ≤ |(∑ n ∈ Finset.range M, p ^ (n + k))
          - ∑' n : ℕ, p ^ (n + k)|
        + |(∑ n ∈ Finset.range L, p ^ (n + k))
          - ∑' n : ℕ, p ^ (n + k)| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

theorem factor_eps_43_prod_geom_partial_shift_cauchy
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M L : ℕ, N ≤ M → N ≤ L →
      |(∑ n ∈ Finset.range M,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
          - ∑ n ∈ Finset.range L,
              (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)|
        < ε := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_cauchy hp0 hp1 k hε

theorem factor_eps_116_prod_geom_partial_shift_cauchy
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M L : ℕ, N ≤ M → N ≤ L →
      |(∑ n ∈ Finset.range M,
            (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (n + k))
          - ∑ n ∈ Finset.range L,
              (fAEps (11 / 6) (35 / 4)
                * fDEps (11 / 6) (35 / 4)) ^ (n + k)|
        < ε := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_cauchy hp0 hp1 k hε
