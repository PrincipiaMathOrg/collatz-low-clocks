import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialSummable

/- Constant-multiple Cauchy form for shifted partial sums,
generic and both thetas, a068 Below consumer. Arithmetic
only; cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until PartialSummable lands. -/

theorem geom_partial_shift_scaled_cauchy
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M L : ℕ, N ≤ M → N ≤ L →
      |c * (∑ n ∈ Finset.range M, p ^ (n + k))
          - c * ∑ n ∈ Finset.range L, p ^ (n + k)| < ε := by
  by_cases hc : c = 0
  · refine ⟨0, fun M L _ _ => ?_⟩
    rw [hc]
    simp [hε]
  · obtain ⟨N, hN⟩ := geom_partial_shift_cauchy hp0 hp1 k
      (div_pos hε (abs_pos.mpr hc))
    refine ⟨N, fun M L hM hL => ?_⟩
    have h := hN M L hM hL
    have heq : c * (∑ n ∈ Finset.range M, p ^ (n + k))
          - c * ∑ n ∈ Finset.range L, p ^ (n + k)
        = c * ((∑ n ∈ Finset.range M, p ^ (n + k))
          - ∑ n ∈ Finset.range L, p ^ (n + k)) := by ring
    rw [heq, abs_mul]
    have hpos : 0 < |c| := abs_pos.mpr hc
    calc |c| * |(∑ n ∈ Finset.range M, p ^ (n + k))
            - ∑ n ∈ Finset.range L, p ^ (n + k)|
        < |c| * (ε / |c|) :=
          mul_lt_mul_of_pos_left h hpos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hpos)

theorem factor_eps_43_prod_geom_partial_shift_scaled_cauchy
    (k : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M L : ℕ, N ≤ M → N ≤ L →
      |c * (∑ n ∈ Finset.range M,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
          - c * ∑ n ∈ Finset.range L,
              (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)|
        < ε := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_cauchy hp0 hp1 k c hε

theorem factor_eps_116_prod_geom_partial_shift_scaled_cauchy
    (k : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M L : ℕ, N ≤ M → N ≤ L →
      |c * (∑ n ∈ Finset.range M,
            (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (n + k))
          - c * ∑ n ∈ Finset.range L,
              (fAEps (11 / 6) (35 / 4)
                * fDEps (11 / 6) (35 / 4)) ^ (n + k)|
        < ε := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_cauchy hp0 hp1 k c hε
