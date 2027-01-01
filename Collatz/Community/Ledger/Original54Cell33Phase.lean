import Collatz.Community.Ledger.Original54CrossedShield
import Collatz.Community.Ledger.OriginalPaidRayResidual

/-! Cell-33 opposite-phase obstruction at q = 39383 (part lean-414d7e21a7ce).
For b = Original54Crossed.B 33 39383 = 12471147951540751666:
T^238 b = 2 and T^238 (9b-1) = 1, the two orbits never agree at the same clock
(so ¬Merged b), yet T^239 b = T^238 (9b-1) (so Meets b (9b-1)). -/

namespace CollatzConjecture.Original54Cell33Phase

abbrev b : ℕ := 12471147951540751666

theorem b_eq : Original54Crossed.B 33 39383 = b := by
  rw [Original54CrossedShield.B33]

theorem low_end : shortcutStep^[238] b = 2 := by decide +kernel
theorem high_end : shortcutStep^[238] (9*b-1) = 1 := by decide +kernel

theorem early (j : Fin 238) : shortcutStep^[j.val] b ≠ shortcutStep^[j.val] (9*b-1) := by
  revert j; decide +kernel

private theorem t1 : shortcutStep 1 = 2 := by decide
private theorem t2 : shortcutStep 2 = 1 := by decide

private theorem phase (m : ℕ) :
    (shortcutStep^[m] 2 = 2 ∧ shortcutStep^[m] 1 = 1) ∨
      (shortcutStep^[m] 2 = 1 ∧ shortcutStep^[m] 1 = 2) := by
  induction m with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rcases ih with ⟨a, c⟩ | ⟨a, c⟩
    · rw [a, c, t1, t2]; exact Or.inr ⟨rfl, rfl⟩
    · rw [a, c, t1, t2]; exact Or.inl ⟨rfl, rfl⟩

theorem never (j : ℕ) : shortcutStep^[j] b ≠ shortcutStep^[j] (9*b-1) := by
  by_cases hj : j < 238
  · exact early ⟨j, hj⟩
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 238 := ⟨j - 238, by omega⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, low_end, high_end]
    rcases phase m with ⟨a, c⟩ | ⟨a, c⟩ <;> rw [a, c] <;> decide

theorem not_merged : ¬OriginalPaidRayResidual.Merged (Original54Crossed.B 33 39383) := by
  rw [b_eq]; rintro ⟨t, h⟩; exact never t h

theorem meets_async : shortcutStep^[239] b = shortcutStep^[238] (9*b-1) := by decide +kernel

theorem meets : Row314SmallerTransfers.Meets (Original54Crossed.B 33 39383) (9*Original54Crossed.B 33 39383-1) := by
  rw [b_eq]; exact ⟨239, 238, meets_async⟩

#print axioms never
#print axioms not_merged
#print axioms meets
end CollatzConjecture.Original54Cell33Phase
