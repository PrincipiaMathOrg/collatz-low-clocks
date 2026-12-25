import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialRemainderTendsto

/- Uniform epsilon form of remainder decay: eventually and
thereafter remainder below epsilon, partial sums within
epsilon of the tsum, both thetas, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-19, do-not-submit until
RemainderTendsto lands. -/

theorem geom_partial_shift_remainder_eventually_forall_lt
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      (∑' n : ℕ, p ^ (n + k))
          - ∑ n ∈ Finset.range M, p ^ (n + k) < ε := by
  obtain ⟨N, hN⟩ :=
    geom_partial_shift_remainder_eventually_lt hp0 hp1 k hε
  refine ⟨N, fun M hNM => ?_⟩
  exact lt_of_le_of_lt
    (geom_partial_shift_remainder_antitone hp0 hp1 hNM k) hN

theorem geom_partial_shift_partial_eventually_forall_abs_lt
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      |(∑ n ∈ Finset.range M, p ^ (n + k))
          - (∑' n : ℕ, p ^ (n + k))| < ε := by
  obtain ⟨N, hN⟩ :=
    geom_partial_shift_remainder_eventually_forall_lt
      hp0 hp1 k hε
  refine ⟨N, fun M hNM => ?_⟩
  have hpos : 0 < (∑' n : ℕ, p ^ (n + k))
      - ∑ n ∈ Finset.range M, p ^ (n + k) := by
    rw [geom_partial_shift_remainder_eq_pow_mul_tsum
      hp0 hp1 M k]
    exact geom_partial_shift_remainder_pow_mul_pos
      hp0 hp1 M k
  have heq : (∑ n ∈ Finset.range M, p ^ (n + k))
        - (∑' n : ℕ, p ^ (n + k))
      = -((∑' n : ℕ, p ^ (n + k))
          - ∑ n ∈ Finset.range M, p ^ (n + k)) := by ring
  rw [heq, abs_neg, abs_of_pos hpos]
  exact hN M hNM

theorem factor_eps_43_prod_geom_partial_shift_remainder_eventually_lt
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ,
      (∑' n : ℕ, (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
          - ∑ n ∈ Finset.range N,
              (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
        < ε := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_remainder_eventually_lt hp0 hp1 k hε

theorem factor_eps_116_prod_geom_partial_shift_remainder_eventually_lt
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ,
      (∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4)) ^ (n + k))
          - ∑ n ∈ Finset.range N,
              (fAEps (11 / 6) (35 / 4)
                * fDEps (11 / 6) (35 / 4)) ^ (n + k)
        < ε := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_remainder_eventually_lt hp0 hp1 k hε

theorem factor_eps_43_prod_geom_partial_shift_remainder_eventually_forall_lt
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      (∑' n : ℕ, (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
          - ∑ n ∈ Finset.range M,
              (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
        < ε := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_remainder_eventually_forall_lt
    hp0 hp1 k hε

theorem factor_eps_116_prod_geom_partial_shift_remainder_eventually_forall_lt
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      (∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4)) ^ (n + k))
          - ∑ n ∈ Finset.range M,
              (fAEps (11 / 6) (35 / 4)
                * fDEps (11 / 6) (35 / 4)) ^ (n + k)
        < ε := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_remainder_eventually_forall_lt
    hp0 hp1 k hε

theorem factor_eps_43_prod_geom_partial_shift_partial_eventually_forall_abs_lt
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      |(∑ n ∈ Finset.range M,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
          - (∑' n : ℕ,
              (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))|
        < ε := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_partial_eventually_forall_abs_lt
    hp0 hp1 k hε

theorem factor_eps_116_prod_geom_partial_shift_partial_eventually_forall_abs_lt
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      |(∑ n ∈ Finset.range M,
            (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (n + k))
          - (∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (n + k))|
        < ε := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_partial_eventually_forall_abs_lt
    hp0 hp1 k hε
