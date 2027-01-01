import Collatz.Community.Ledger.SpikeBudgetCore

namespace SpikeBudgetNecessity

/-- Second staged slice for the spike-budget abstract budget.
Finite necessity/sufficiency arithmetic only: if every summand is
at least `c > 0` and the total budget `M + sum + R ≤ B` with
`M, R ≥ 0`, then `N * c ≤ B`, so the count is capped by the
budget; dually, if every summand is at most `c` and `N * c ≤ B`
with `M + R ≤ B'`, the total is at most `B + B'`. The `o(s)`
asymptotics, exp-loss identification, logM/logR definitions, and
any StepOnS/Q(B) chain remain unproved; per the critic steer this
is a model identity, not a link to a named buyer. -/
theorem count_cap_of_budget {N : ℕ} {c M R B : ℚ} {f : ℕ → ℚ}
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hge : ∀ i, i < N → c ≤ f i)
    (hB : M + (∑ i ∈ Finset.range N, f i) + R ≤ B) :
    N * c ≤ B := by
  have h := SpikeBudget.le_sum_of_forall_ge hge
  linarith

theorem total_le_of_count_cap {N : ℕ} {c M R B B' : ℚ} {f : ℕ → ℚ}
    (hle : ∀ i, i < N → f i ≤ c)
    (hN : N * c ≤ B) (hMR : M + R ≤ B') :
    M + (∑ i ∈ Finset.range N, f i) + R ≤ B + B' := by
  have h := SpikeBudget.sum_le_of_forall_le hle
  linarith

theorem package {N : ℕ} {c M R B : ℚ} {f : ℕ → ℚ}
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hc : 0 < c)
    (hge : ∀ i, i < N → c ≤ f i)
    (hB : M + (∑ i ∈ Finset.range N, f i) + R ≤ B) :
    N * c ≤ B ∧ (N : ℚ) ≤ B / c := by
  refine ⟨count_cap_of_budget hM hR hge hB, ?_⟩
  have h := count_cap_of_budget hM hR hge hB
  rw [le_div_iff₀ hc]
  linarith [h]

end SpikeBudgetNecessity
