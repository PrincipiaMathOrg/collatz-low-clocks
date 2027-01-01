import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialRemainderPow

/- Remainder tends to zero and partial sums tend to the
tsum, both thetas, a068 Below consumer. Arithmetic only;
cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, do-not-submit until RemainderPow lands. -/

open Filter Topology

theorem geom_partial_shift_remainder_tendsto_zero
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range N, p ^ (n + k))
      atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (by rw [abs_of_pos hp0]; exact hp1)).mul_const
    (∑' n : ℕ, p ^ (n + k))
  simp only [zero_mul] at h
  exact Filter.Tendsto.congr
    (fun N => (geom_partial_shift_remainder_eq_pow_mul_tsum
      hp0 hp1 N k).symm) h

theorem geom_partial_shift_tendsto_tsum
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.range N, p ^ (n + k))
      atTop (𝓝 (∑' n : ℕ, p ^ (n + k))) := by
  have h : Tendsto (fun N : ℕ => (∑' n : ℕ, p ^ (n + k))
        - ((∑' n : ℕ, p ^ (n + k))
          - ∑ n ∈ Finset.range N, p ^ (n + k)))
      atTop (𝓝 ((∑' n : ℕ, p ^ (n + k)) - 0)) :=
    tendsto_const_nhds.sub
      (geom_partial_shift_remainder_tendsto_zero hp0 hp1 k)
  simp only [sub_zero] at h
  refine Filter.Tendsto.congr (fun N => ?_) h
  ring

theorem geom_partial_shift_remainder_eventually_lt
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range N, p ^ (n + k) < ε := by
  have h := geom_partial_shift_remainder_tendsto_zero
    hp0 hp1 k
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  have hdist := hN N le_rfl
  rw [dist_zero_right] at hdist
  have hpos : 0 < (∑' n : ℕ, p ^ (n + k))
      - ∑ n ∈ Finset.range N, p ^ (n + k) := by
    rw [geom_partial_shift_remainder_eq_pow_mul_tsum
      hp0 hp1 N k]
    exact geom_partial_shift_remainder_pow_mul_pos
      hp0 hp1 N k
  rwa [Real.norm_eq_abs, abs_of_pos hpos] at hdist

theorem factor_eps_43_prod_geom_partial_shift_remainder_tendsto_zero
    (k : ℕ) :
    Tendsto (fun N : ℕ =>
        (∑' n : ℕ, (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
          - ∑ n ∈ Finset.range N,
              (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
      atTop (𝓝 0) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_remainder_tendsto_zero hp0 hp1 k

theorem factor_eps_116_prod_geom_partial_shift_remainder_tendsto_zero
    (k : ℕ) :
    Tendsto (fun N : ℕ =>
        (∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4)) ^ (n + k))
          - ∑ n ∈ Finset.range N,
              (fAEps (11 / 6) (35 / 4)
                * fDEps (11 / 6) (35 / 4)) ^ (n + k))
      atTop (𝓝 0) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_remainder_tendsto_zero hp0 hp1 k

theorem factor_eps_43_prod_geom_partial_shift_tendsto_tsum
    (k : ℕ) :
    Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.range N,
          (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
      atTop (𝓝 (∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_tendsto_tsum hp0 hp1 k

theorem factor_eps_116_prod_geom_partial_shift_tendsto_tsum
    (k : ℕ) :
    Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.range N,
          (fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4)) ^ (n + k))
      atTop (𝓝 (∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
        * fDEps (11 / 6) (35 / 4)) ^ (n + k))) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_tendsto_tsum hp0 hp1 k
