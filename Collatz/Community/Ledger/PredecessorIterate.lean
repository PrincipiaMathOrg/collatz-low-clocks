import Collatz.Community.Ledger.PredecessorClosure

/-!
k-step predecessor-tree closure for Meets/Path
(lean-663af92aa6ea, follow-up to PredecessorClosure 40bdff36).

Path/Meets endpoints enlarge to full predecessor trees: any `x` with
`shortcutStep^[k] x = y` can replace `y` as a left endpoint, and in
particular `2^k * n` can replace `n` for every `k`.

Guard: Below/B existence and path existence for concrete windows are
NOT established here.
-/

namespace CollatzConjecture.PredecessorIterate

open Row314SmallerTransfers (Meets)
open LabelGraphPathTransfer (Path)
open PredecessorClosure (meets_of_step meets_pred_iff path_of_step
  step_two_mul path_two_mul)

/-- General predecessor chain: `shortcutStep^[k] x = y` preserves
Meets in both directions. -/
theorem meets_iterate_pred_iff {k x y z : ℕ}
    (h : shortcutStep^[k] x = y) : Meets x z ↔ Meets y z := by
  induction k generalizing x with
  | zero =>
      simp only [Function.iterate_zero, id_eq] at h
      rw [h]
  | succ k ih =>
      rw [Function.iterate_succ_apply] at h
      exact (meets_pred_iff rfl).trans (ih h)

/-- General predecessor chain for Path left endpoints. -/
theorem path_iterate_pred {S : Set ℕ} {k x y z : ℕ}
    (h : shortcutStep^[k] x = y) (p : Path S y z) : Path S x z := by
  induction k generalizing x with
  | zero =>
      simp only [Function.iterate_zero, id_eq] at h
      rw [h]; exact p
  | succ k ih =>
      rw [Function.iterate_succ_apply] at h
      exact path_of_step rfl (ih h)

/-- Even predecessor tree: `Meets (2^k * n) z ↔ Meets n z`. -/
theorem meets_two_pow_mul_iff (k n z : ℕ) :
    Meets (2 ^ k * n) z ↔ Meets n z := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
      rw [h]
      exact (meets_pred_iff (step_two_mul (2 ^ k * n))).trans ih

/-- Even predecessor tree for Path: `Path S n z` gives
`Path S (2^k * n) z` for every `k`. -/
theorem path_two_pow_mul {S : Set ℕ} (k : ℕ) {n z : ℕ}
    (p : Path S n z) : Path S (2 ^ k * n) z := by
  induction k with
  | zero => simpa using p
  | succ k ih =>
      have h : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
      rw [h]
      exact path_two_mul ih

end CollatzConjecture.PredecessorIterate
