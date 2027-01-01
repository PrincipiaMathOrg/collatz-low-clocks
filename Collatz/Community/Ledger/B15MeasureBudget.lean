import Mathlib

namespace CollatzConjecture.B15MeasureBudget

open Finset Filter Topology

/-- Density lower bound from a removal budget. `μ n = live n / 3^n`,
`δ j` is the density removed at step `j → j+1`
(`δ j = removed (j+1) / 3^(j+1)` in the tree model).
Depth 4 has 53 live nodes: `μ 4 = 53/81`. If total removals from
depth 4 to `n` are at most `158/1000`, then `μ n ≥ 49/100`.
Exact arithmetic: `53/81 - 158/1000 = 20101/40500 ≥ 49/100`. -/
theorem density_ge {μ δ : ℕ → ℝ} {n : ℕ} (hn : 4 ≤ n)
    (hμ4 : μ 4 = 53 / 81)
    (hstep : ∀ j, μ (j + 1) = μ j - δ j)
    (hbudget : ∑ j ∈ Finset.Ico 4 n, δ j ≤ 158 / 1000) :
    49 / 100 ≤ μ n := by
  have htele : μ 4 - μ n = ∑ j ∈ Finset.Ico 4 n, δ j := by
    have h : ∀ m, μ 4 - μ (4 + m) = ∑ j ∈ Finset.Ico 4 (4 + m), δ j := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 4 + (m + 1) = 4 + m + 1 by ring,
          Finset.sum_Ico_succ_top (by omega : 4 ≤ 4 + m)]
        have h1 : μ (4 + m + 1) = μ (4 + m) - δ (4 + m) := hstep (4 + m)
        rw [h1]
        linarith [ih]
    obtain ⟨m, rfl⟩ : ∃ m, n = 4 + m := ⟨n - 4, by omega⟩
    exact h m
  rw [hμ4] at htele
  linarith [hbudget, htele]

/-- No uniform contraction: a density bounded below by `49/100` at
every depth cannot satisfy `d (N+m) ≤ (λ/3)^m * d N` for all `m`
with `0 ≤ λ < 3` (the geometric factor tends to 0). In the tree
model this is the injection of live nodes into survivors at `n+9`
contradicting an eventual child/parent ratio bound `λ < 3`. -/
theorem no_uniform_contraction {d : ℕ → ℝ} {lam : ℝ} {N : ℕ}
    (hlam0 : 0 ≤ lam) (hlam : lam < 3)
    (hd : ∀ m, 49 / 100 ≤ d (N + m))
    (hcontract : ∀ m, d (N + m) ≤ (lam / 3) ^ m * d N) :
    False := by
  have hr : lam / 3 < 1 := by linarith
  have hr0 : 0 ≤ lam / 3 := by positivity
  have htend : Tendsto (fun m : ℕ => (lam / 3) ^ m * d N) atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr
    simpa using h.mul_const (d N)
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds (show (0:ℝ) < 49 / 100 by norm_num))).exists
  have h1 := hd m
  have h2 := hcontract m
  linarith

/-- Combined form: budget density at all depths `≥ 4` plus an
eventual ratio bound `λ < 3` (in density form) is impossible. -/
theorem budget_no_contraction {μ δ : ℕ → ℝ} {lam : ℝ} {N : ℕ}
    (hμ4 : μ 4 = 53 / 81)
    (hstep : ∀ j, μ (j + 1) = μ j - δ j)
    (hbudget : ∀ n, 4 ≤ n → ∑ j ∈ Finset.Ico 4 n, δ j ≤ 158 / 1000)
    (hlam0 : 0 ≤ lam) (hlam : lam < 3) (hN : 4 ≤ N)
    (hcontract : ∀ m, μ (N + m) ≤ (lam / 3) ^ m * μ N) :
    False := by
  apply no_uniform_contraction hlam0 hlam _ hcontract
  intro m
  exact density_ge (by omega) hμ4 hstep (hbudget (N + m) (by omega))

end CollatzConjecture.B15MeasureBudget
