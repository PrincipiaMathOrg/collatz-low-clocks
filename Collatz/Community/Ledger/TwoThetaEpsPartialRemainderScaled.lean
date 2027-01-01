import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialRemainderEps

/- Scaled remainder decay: constant multiples of the
remainder tend to zero and are eventually below epsilon
in absolute value; scaled partial sums tend to the scaled
tsum. Both thetas, a068 Below consumer. Arithmetic only;
cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until RemainderEps lands. -/

open Filter Topology

theorem geom_partial_shift_scaled_remainder_tendsto_zero
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (C : ℝ) :
    Tendsto (fun N : ℕ => C * ((∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range N, p ^ (n + k)))
      atTop (𝓝 0) := by
  have h := (geom_partial_shift_remainder_tendsto_zero
    hp0 hp1 k).const_mul C
  simpa using h

theorem geom_partial_shift_scaled_partial_tendsto
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (C : ℝ) :
    Tendsto (fun N : ℕ =>
        C * ∑ n ∈ Finset.range N, p ^ (n + k))
      atTop (𝓝 (C * ∑' n : ℕ, p ^ (n + k))) :=
  (geom_partial_shift_tendsto_tsum hp0 hp1 k).const_mul C

theorem geom_partial_shift_scaled_remainder_eventually_forall_abs_lt
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      |C * ((∑' n : ℕ, p ^ (n + k))
          - ∑ n ∈ Finset.range M, p ^ (n + k))| < ε := by
  have h := geom_partial_shift_scaled_remainder_tendsto_zero
    hp0 hp1 k C
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun M hNM => ?_⟩
  have hdist := hN M hNM
  rwa [dist_zero_right, Real.norm_eq_abs] at hdist

theorem factor_eps_43_prod_geom_partial_shift_scaled_remainder_tendsto_zero
    (k : ℕ) (C : ℝ) :
    Tendsto (fun N : ℕ => C *
        ((∑' n : ℕ, (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
          - ∑ n ∈ Finset.range N,
              (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)))
      atTop (𝓝 0) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_remainder_tendsto_zero
    hp0 hp1 k C

theorem factor_eps_116_prod_geom_partial_shift_scaled_remainder_tendsto_zero
    (k : ℕ) (C : ℝ) :
    Tendsto (fun N : ℕ => C *
        ((∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4)) ^ (n + k))
          - ∑ n ∈ Finset.range N,
              (fAEps (11 / 6) (35 / 4)
                * fDEps (11 / 6) (35 / 4)) ^ (n + k)))
      atTop (𝓝 0) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_remainder_tendsto_zero
    hp0 hp1 k C

theorem factor_eps_43_prod_geom_partial_shift_scaled_partial_tendsto
    (k : ℕ) (C : ℝ) :
    Tendsto (fun N : ℕ => C *
        ∑ n ∈ Finset.range N,
          (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
      atTop (𝓝 (C * ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_partial_tendsto hp0 hp1 k C

theorem factor_eps_116_prod_geom_partial_shift_scaled_partial_tendsto
    (k : ℕ) (C : ℝ) :
    Tendsto (fun N : ℕ => C *
        ∑ n ∈ Finset.range N,
          (fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4)) ^ (n + k))
      atTop (𝓝 (C * ∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
        * fDEps (11 / 6) (35 / 4)) ^ (n + k))) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_partial_tendsto hp0 hp1 k C

theorem factor_eps_43_prod_geom_partial_shift_scaled_remainder_eventually_forall_abs_lt
    (k : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      |C * ((∑' n : ℕ, (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
          - ∑ n ∈ Finset.range M,
              (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))|
        < ε := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact
    geom_partial_shift_scaled_remainder_eventually_forall_abs_lt
      hp0 hp1 k C hε

theorem factor_eps_116_prod_geom_partial_shift_scaled_remainder_eventually_forall_abs_lt
    (k : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      |C * ((∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4)) ^ (n + k))
          - ∑ n ∈ Finset.range M,
              (fAEps (11 / 6) (35 / 4)
                * fDEps (11 / 6) (35 / 4)) ^ (n + k))|
        < ε := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact
    geom_partial_shift_scaled_remainder_eventually_forall_abs_lt
      hp0 hp1 k C hε
