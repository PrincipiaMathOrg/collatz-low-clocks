import Collatz.Community.Ledger.PredecessorIterate

/-!
Right-endpoint k-step predecessor closure for Meets/Path
(lean-5167d26a5137, consumer think-a06866fdbb25 shape B/C).
Completes PredecessorIterate (6458e369, left endpoints) using
PredecessorClosure.path_step_right (40bdff36).
Guard: Below/B existence, concrete-window path existence NOT
established.
-/

namespace CollatzConjecture.PredecessorRight

open Row314SmallerTransfers (Meets)
open LabelGraphPathTransfer (Path)
open MeetsQTransfer (meets_symm)
open PredecessorClosure (path_step_right)
open PredecessorIterate (meets_iterate_pred_iff
  meets_two_pow_mul_iff)

theorem meets_iterate_pred_right_iff {k x y z : ℕ}
    (h : shortcutStep^[k] x = y) : Meets z x ↔ Meets z y :=
  ⟨fun m => meets_symm ((meets_iterate_pred_iff h).mp
      (meets_symm m)),
   fun m => meets_symm ((meets_iterate_pred_iff h).mpr
      (meets_symm m))⟩

theorem path_iterate_pred_right {S : Set ℕ} {k x y z : ℕ}
    (h : shortcutStep^[k] x = y) (p : Path S z y) :
    Path S z x := by
  induction k generalizing x with
  | zero =>
      simp only [Function.iterate_zero, id_eq] at h
      rw [h]; exact p
  | succ k ih =>
      rw [Function.iterate_succ_apply] at h
      exact path_step_right rfl (ih h)

theorem meets_two_pow_mul_right_iff (k n z : ℕ) :
    Meets z (2 ^ k * n) ↔ Meets z n :=
  ⟨fun m => meets_symm ((meets_two_pow_mul_iff k n z).mp
      (meets_symm m)),
   fun m => meets_symm ((meets_two_pow_mul_iff k n z).mpr
      (meets_symm m))⟩

theorem path_two_pow_mul_right {S : Set ℕ} (k : ℕ)
    {n z : ℕ} (p : Path S z n) : Path S z (2 ^ k * n) := by
  induction k with
  | zero => simpa using p
  | succ k ih =>
      have h : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
      rw [h]
      exact path_step_right
        (PredecessorClosure.step_two_mul (2 ^ k * n)) ih

end CollatzConjecture.PredecessorRight
