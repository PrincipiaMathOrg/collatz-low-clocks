import Mathlib

namespace CollatzConjecture.ClosureSoundnessDP

/-- Closure soundness induction core (conditional interface): if a
certificate predicate holds at base and is preserved by each DP step,
it holds at every depth. Identifying the DP certificate/closure with
`P`/step is unproved. -/
theorem closure_soundness {P : ℕ → Prop}
    (hbase : P 0) (hstep : ∀ n, P n → P (n + 1)) :
    ∀ n, P n := by
  intro n
  induction n with
  | zero => exact hbase
  | succ k ih => exact hstep k ih

theorem closure_soundness_bounded {P : ℕ → Prop} {N : ℕ}
    (hbase : P 0) (hstep : ∀ n, n < N → P n → P (n + 1)) :
    ∀ n ≤ N, P n := by
  intro n hn
  induction n with
  | zero => exact hbase
  | succ k ih =>
      exact hstep k (by omega) (ih (by omega))

end CollatzConjecture.ClosureSoundnessDP
