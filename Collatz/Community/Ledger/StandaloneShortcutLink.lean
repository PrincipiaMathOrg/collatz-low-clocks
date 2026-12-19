import Collatz.Community.Ledger.ShortcutCopy
import Collatz.Community.Ledger.StandaloneShortcut

/-!
# The starter module for standalone files, in the ledger's terms

`StandaloneShortcut` imports nothing, so it has its own step `T`, iterate `iter`, odd count and
counting function. This file proves once that they are the ledger's:

| in `StandaloneShortcut` | in the ledger's terms | lemma |
| --- | --- | --- |
| `T`, `iter k n` | `shortcutStep`, `shortcutStep^[k] n` | `standalone_isShortcutCopy`, `T_eq_shortcutStep`, `iter_eq_iterate` |
| `∀ n, P n ↔ P (T n)` | `∀ n, P n ↔ P (shortcutStep n)` | `label_iff` |
| `∃ a, iter a n = 1` | `ReachesOne n` | `reach_iff` |
| `Meets x y` | `ShortcutMeets x y` | `meets_iff` |
| `Paid B` | `ShortcutMeets B (9 * B - 1)` | `paid_iff` |
| `ClassPaid f r M` | every `f u` with `u % M = r` meets `9 * f u - 1` | `classPaid_iff` |
| `oddCount` | `shortcutOddCount` | `oddCount_eq_shortcutOddCount` |
| `count p L` | `Nat.count (fun r => p r = true) L` | `count_eq_natCount` |

A file that imports `StandaloneShortcut` and proves its results about `T`, `iter` and `Paid`
needs no link of its own: its theorems are read on the ledger's definitions through the lemmas
above. The two examples at the end show how.
-/

namespace CollatzConjecture

open Function

/-- The starter module's step and iterate are the ledger's shortcut step and its iterate. -/
theorem standalone_isShortcutCopy : IsShortcutCopy Standalone.T Standalone.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

namespace Standalone

theorem T_eq_shortcutStep : T = shortcutStep :=
  standalone_isShortcutCopy.step_eq

theorem iter_eq_iterate (k n : ℕ) : iter k n = shortcutStep^[k] n :=
  standalone_isShortcutCopy.iter_eq k n

/-- The starter module's step and the ledger's step have the same invariant labels. -/
theorem label_iff {P : ℕ → Prop} : (∀ n, P n ↔ P (T n)) ↔ ∀ n, P n ↔ P (shortcutStep n) :=
  standalone_isShortcutCopy.label_iff

theorem reach_iff (n : ℕ) : (∃ a : ℕ, iter a n = 1) ↔ ReachesOne n :=
  standalone_isShortcutCopy.reach_iff n

theorem meets_iff (x y : ℕ) : Meets x y ↔ ShortcutMeets x y :=
  standalone_isShortcutCopy.meet_iff x y

/-- **`Paid B` says that `B` and `9 * B - 1` meet**, in the ledger's sense. -/
theorem paid_iff (B : ℕ) : Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  standalone_isShortcutCopy.paid_iff B

theorem classPaid_iff (f : ℕ → ℕ) (r M : ℕ) :
    ClassPaid f r M ↔ ∀ u : ℕ, u % M = r → ShortcutMeets (f u) (9 * f u - 1) :=
  forall₂_congr fun u _ => paid_iff (f u)

theorem oddCount_eq_shortcutOddCount : oddCount = shortcutOddCount :=
  eq_shortcutOddCount_of_rec' (fun _ => rfl) fun k n => by
    rw [oddCount_succ, T_eq_shortcutStep, ite_mod_two_eq_one_eq_mod_two]

/-- The starter module's count is Mathlib's `Nat.count` of the predicate `p r = true`. -/
theorem count_eq_natCount (p : ℕ → Bool) (L : ℕ) :
    count p L = Nat.count (fun r => p r = true) L := by
  induction L with
  | zero => rw [count_zero, Nat.count_zero]
  | succ L ih => rw [count_succ, Nat.count_succ, ih]

end Standalone

/-- Two arrivals at `1`, stated for the starter module's iterate, give a meeting in the
ledger's sense. -/
example {x y a b : ℕ} (hx : Standalone.iter a x = 1) (hy : Standalone.iter b y = 1) :
    ShortcutMeets x y :=
  (Standalone.meets_iff x y).mp (Standalone.meets_of_arrivals hx hy)

/-- A comparison proved from `Paid` for labels of the starter module's step holds for every
label of the ledger's step. -/
example {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ} (h : Standalone.Paid B) :
    P B ↔ P (9 * B - 1) :=
  Standalone.q_of_paid (Standalone.label_iff.mpr hP) h

#print axioms standalone_isShortcutCopy
#print axioms Standalone.T_eq_shortcutStep
#print axioms Standalone.iter_eq_iterate
#print axioms Standalone.label_iff
#print axioms Standalone.reach_iff
#print axioms Standalone.meets_iff
#print axioms Standalone.paid_iff
#print axioms Standalone.classPaid_iff
#print axioms Standalone.oddCount_eq_shortcutOddCount
#print axioms Standalone.count_eq_natCount

end CollatzConjecture
