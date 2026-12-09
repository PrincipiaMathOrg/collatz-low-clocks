import Collatz.Community.Ledger.TriplingDyadicRankInterval

/-! Strong induction at one fixed original-parent budget.  The step may
use any already proved labels strictly below the current input. -/
namespace CollatzConjecture.TriplingAffineInitialSegment

theorem paid_of_step {P : ℕ → Prop} {C K wallet : ℕ}
    (step : ∀ n : ℕ, 1 < n → C * n + K ≤ wallet →
      (∀ m : ℕ, 0 < m → m < n → (P m ↔ P 1)) → (P n ↔ P 1))
    {n : ℕ} (pos : 0 < n) (room : C * n + K ≤ wallet) : P n ↔ P 1 := by
  suffices all : ∀ k : ℕ, 0 < k → C * k + K ≤ wallet → (P k ↔ P 1) from all n pos room
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro positive budget
    by_cases one : k=1
    · subst k
      rfl
    apply step k (by omega) budget
    intro m mp mk
    exact ih m mk mp ((Nat.add_le_add_right
      (Nat.mul_le_mul_left C (Nat.le_of_lt mk)) K).trans budget)

theorem paid_of_strict_descent {P : ℕ → Prop} {C K wallet : ℕ}
    (descend : ∀ n : ℕ, 1 < n → C * n + K ≤ wallet →
      ∃ m : ℕ, 0 < m ∧ m < n ∧ (P n ↔ P m))
    {n : ℕ} (pos : 0 < n) (room : C * n + K ≤ wallet) : P n ↔ P 1 := by
  apply paid_of_step (C:=C) (K:=K) (wallet:=wallet) _ pos room
  intro k hk budget ih
  obtain ⟨m,mp,mk,equiv⟩ := descend k hk budget
  exact equiv.trans (ih m mp mk)

#print axioms paid_of_step
#print axioms paid_of_strict_descent
end CollatzConjecture.TriplingAffineInitialSegment
