import Collatz.Community.Ledger.Tranche32AuditCore

namespace SpikeBudget

/-- Abstract spike-budget core for lean-22de23029037.
Finite-sum bounds only: bounded summands give a linear budget,
summands bounded below force a linear budget. The `o(s)`
asymptotics, exp-loss identification, and any StepOnS/Q(B)
chain remain unproved; per the critic steer this is a model
identity, not a link to a named buyer. -/
theorem sum_le_of_forall_le {N : ℕ} {c : ℚ} {f : ℕ → ℚ}
    (h : ∀ i, i < N → f i ≤ c) :
    (∑ i ∈ Finset.range N, f i) ≤ N * c := by
  calc (∑ i ∈ Finset.range N, f i)
      ≤ ∑ _i ∈ Finset.range N, c :=
        Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))
    _ = N * c := by simp [Finset.sum_const, nsmul_eq_mul]

theorem le_sum_of_forall_ge {N : ℕ} {c : ℚ} {f : ℕ → ℚ}
    (h : ∀ i, i < N → c ≤ f i) :
    N * c ≤ ∑ i ∈ Finset.range N, f i := by
  calc N * c = ∑ _i ∈ Finset.range N, c := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range N, f i :=
        Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))

theorem budget_package {N : ℕ} {c M R : ℚ} {f : ℕ → ℚ}
    (hN : 0 ≤ (N : ℚ)) (hc : 0 ≤ c)
    (h : ∀ i, i < N → f i ≤ c) :
    M + (∑ i ∈ Finset.range N, f i) + R ≤ M + N * c + R := by
  have := sum_le_of_forall_le h
  linarith

end SpikeBudget
