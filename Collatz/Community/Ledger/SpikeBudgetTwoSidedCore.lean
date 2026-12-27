import Collatz.Community.Ledger.SpikeBudgetNecessityCore

namespace SpikeBudgetTwoSided

/-- Third staged slice for the spike-budget abstract budget.
Finite two-sided arithmetic only: if every summand lies between
`c` and `d`, then `N*c ≤ sum ≤ N*d`; if moreover the total
budget `M + sum + R ≤ B` with `M + R > 0`, the count cap is
strict, `N*c < B`; and the average of the summands (for `N > 0`)
lies between `c` and `d`. The `o(s)` asymptotics, exp-loss
identification, logM/logR definitions, and any StepOnS/Q(B)
chain remain unproved; per the critic steer this is a model
identity, not a link to a named buyer. -/
theorem sum_between {N : ℕ} {c d : ℚ} {f : ℕ → ℚ}
    (hge : ∀ i, i < N → c ≤ f i)
    (hle : ∀ i, i < N → f i ≤ d) :
    N * c ≤ (∑ i ∈ Finset.range N, f i) ∧
    (∑ i ∈ Finset.range N, f i) ≤ N * d :=
  ⟨SpikeBudget.le_sum_of_forall_ge hge,
   SpikeBudget.sum_le_of_forall_le hle⟩

theorem count_cap_strict {N : ℕ} {c M R B : ℚ} {f : ℕ → ℚ}
    (hMR : 0 < M + R)
    (hge : ∀ i, i < N → c ≤ f i)
    (hB : M + (∑ i ∈ Finset.range N, f i) + R ≤ B) :
    N * c < B := by
  have h := SpikeBudget.le_sum_of_forall_ge hge
  linarith

theorem average_between {N : ℕ} {c d : ℚ} {f : ℕ → ℚ}
    (hN : 0 < N)
    (hge : ∀ i, i < N → c ≤ f i)
    (hle : ∀ i, i < N → f i ≤ d) :
    c ≤ (∑ i ∈ Finset.range N, f i) / N ∧
    (∑ i ∈ Finset.range N, f i) / N ≤ d := by
  obtain ⟨h1, h2⟩ := sum_between hge hle
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  constructor
  · rw [le_div_iff₀ hN']; linarith
  · rw [div_le_iff₀ hN']; linarith

theorem package {N : ℕ} {c d M R B : ℚ} {f : ℕ → ℚ}
    (hMR : 0 < M + R)
    (hge : ∀ i, i < N → c ≤ f i)
    (hle : ∀ i, i < N → f i ≤ d)
    (hB : M + (∑ i ∈ Finset.range N, f i) + R ≤ B) :
    N * c < B ∧ (∑ i ∈ Finset.range N, f i) ≤ N * d :=
  ⟨count_cap_strict hMR hge hB, (sum_between hge hle).2⟩

end SpikeBudgetTwoSided
