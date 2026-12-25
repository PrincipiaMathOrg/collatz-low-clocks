import Mathlib
import Collatz.Community.Ledger.AdjacentMergeRow18717

/-! # Shortcut stopping times are unbounded

From the odd run `T^j (2^j c - 1) = 3^j c - 1` (`AdjacentMergeRow18717.odd_run`): the orbit of
`2^k - 1` stays at or above its start for the first `k` steps. So no fixed number of steps
`K` makes every `n ≥ 2` drop below itself, and the descent checks in the ledger cannot be
replaced by a uniform step bound. -/

namespace CollatzConjecture.StoppingTimeUnbounded



open CollatzConjecture

theorem rise {k j : ℕ} (hj : j ≤ k) :
    shortcutStep^[j] (2 ^ k - 1) = 3 ^ j * 2 ^ (k - j) - 1 := by
  have h := AdjacentMergeRow18717.odd_run j (2 ^ (k - j)) (by positivity)
  rwa [← pow_add, Nat.add_sub_cancel' hj] at h

theorem le_rise {k j : ℕ} (hj : j ≤ k) : 2 ^ k - 1 ≤ shortcutStep^[j] (2 ^ k - 1) := by
  rw [rise hj]
  have : 2 ^ k ≤ 3 ^ j * 2 ^ (k - j) := by
    calc 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
      _ ≤ 3 ^ j * 2 ^ (k - j) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) j)
  omega

/-- For every `K` some `n ≥ 2` has not dropped below itself after `K` steps. -/
theorem unbounded (K : ℕ) : ∃ n, 2 ≤ n ∧ ∀ j ≤ K, n ≤ shortcutStep^[j] n := by
  refine ⟨2 ^ (K + 2) - 1, ?_, fun j hj => le_rise (by omega)⟩
  have : 4 ≤ 2 ^ (K + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end CollatzConjecture.StoppingTimeUnbounded
