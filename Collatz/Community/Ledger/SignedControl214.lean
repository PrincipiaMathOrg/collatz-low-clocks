import Mathlib
import Collatz.Ledger.GapTwoDyadicAdaptive

/-!
# Signed control for profile (2;1,4): the comparison fails at the integer parent -134

`zStep` is the shortcut map on all integers; it agrees with `shortcutStep` on
naturals (`zStep_natCast`). For k = -1 the parent B = 10 + 144 k = -134 enters
the cycle of -17 and 9 B - 1 = -1207 enters the cycle of -5, so the invariant
predicate "reaches -17" separates the two arms (`control`, `comparison_fails`).
Any argument for the comparison on naturals that uses only identities valid on
all integers of a residue class is therefore refuted at k = -1.
No statement about natural parents is proved here.
-/
namespace CollatzConjecture.SignedControl214
open Function

def zStep (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem zStep_natCast (n : ℕ) : zStep (n : ℤ) = (shortcutStep n : ℤ) := by
  unfold zStep shortcutStep
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h1 : Even (2 * m) := even_two_mul m
    have h2 : ((2 * m : ℕ) : ℤ) % 2 = 0 := by omega
    rw [if_pos h1, if_pos h2]
    omega
  · have h1 : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)
    have h2 : ¬ ((2 * m + 1 : ℕ) : ℤ) % 2 = 0 := by omega
    rw [if_neg h1, if_neg h2]
    omega

/-- The invariant predicate: the integer orbit reaches -17. -/
def Reaches17 (n : ℤ) : Prop := ∃ i, zStep^[i] n = -17

theorem reaches17_step (n : ℤ) : Reaches17 n ↔ Reaches17 (zStep n) := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero =>
      have e : n = -17 := hi
      rw [e]
      exact ⟨10, by decide⟩
    | succ i =>
      rw [iterate_succ_apply] at hi
      exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i + 1, by rw [iterate_succ_apply]; exact hi⟩

theorem lower_arm : Reaches17 (-134) := ⟨14, by decide⟩

theorem five_closed (n : ℤ) (h : n = -5 ∨ n = -7 ∨ n = -10) :
    zStep n = -5 ∨ zStep n = -7 ∨ zStep n = -10 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem five_iterate (i : ℕ) (n : ℤ) (h : n = -5 ∨ n = -7 ∨ n = -10) :
    zStep^[i] n = -5 ∨ zStep^[i] n = -7 ∨ zStep^[i] n = -10 := by
  induction i generalizing n with
  | zero => exact h
  | succ i ih =>
    rw [iterate_succ_apply]
    exact ih (zStep n) (five_closed n h)

theorem upper_prefix : ∀ i, i < 19 → zStep^[i] (-1207) ≠ -17 := by decide

theorem upper_arm : ¬ Reaches17 (-1207) := by
  rintro ⟨i, hi⟩
  by_cases h : i < 19
  · exact upper_prefix i h hi
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 19 := ⟨i - 19, by omega⟩
    rw [iterate_add_apply, show zStep^[19] (-1207) = -5 by decide] at hi
    rcases five_iterate j (-5) (Or.inl rfl) with e | e | e <;>
      (rw [hi] at e; exact absurd e (by decide))

/-- At k = -1: an invariant predicate holding at B = -134 and failing at 9 B - 1. -/
theorem control :
    ∃ P : ℤ → Prop, (∀ n, P n ↔ P (zStep n)) ∧ P (10 + 144 * (-1)) ∧
      ¬ P (9 * (10 + 144 * (-1)) - 1) := by
  refine ⟨Reaches17, reaches17_step, ?_, ?_⟩
  · rw [show (10 + 144 * (-1) : ℤ) = -134 by norm_num]
    exact lower_arm
  · rw [show (9 * (10 + 144 * (-1)) - 1 : ℤ) = -1207 by norm_num]
    exact upper_arm

theorem comparison_fails :
    ¬ ∀ P : ℤ → Prop, (∀ n, P n ↔ P (zStep n)) →
      (P (10 + 144 * (-1)) ↔ P (9 * (10 + 144 * (-1)) - 1)) := by
  intro h
  obtain ⟨P, hp, a, b⟩ := control
  exact b ((h P hp).mp a)

end CollatzConjecture.SignedControl214
