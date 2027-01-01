import Collatz.Community.Ledger.ShortcutBasics

/-!
# A private copy of the shortcut step, identified once

Many files define their own step `T` and their own recursive iterate `iter`, and prove their
results about those. Such a result says nothing about the ledger's `shortcutStep` until the copy
is identified with it. `IsShortcutCopy T iter` records the identification, and the lemmas below
carry the usual statements across it.

To link a file:

```
theorem myCopy : IsShortcutCopy My.T My.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
```

* The first argument is `My.T = shortcutStep`. `ShortcutBasics` proves it for the three usual
  spellings: `eq_shortcutStep_of_mod_two` (test `n % 2 = 0`), `eq_shortcutStep_of_mod_two_eq_one`
  (test `n % 2 = 1`, odd branch first) and `eq_shortcutStep_of_two_mul` (values at `2 * n` and
  `2 * n + 1`). A step written with `Even n` is `shortcutStep` by `funext fun _ => rfl`.
* Use `of_step_last` when `iter (k + 1) n = T (iter k n)`, and `of_step_first` when
  `iter (k + 1) n = iter k (T n)`.

What a copy gives:

| statement about the copy | in the ledger's terms | lemma |
| --- | --- | --- |
| `T n` | `shortcutStep n` | `step_eq`, `step_apply` |
| `iter k n` | `shortcutStep^[k] n` | `iter_eq` |
| `∀ n, P n ↔ P (T n)` | `∀ n, P n ↔ P (shortcutStep n)` | `label`, `label_iff` |
| `∃ a, iter a n = 1` | `ReachesOne n` | `reach_iff` |
| `∃ a b, iter a x = iter b y` | `ShortcutMeets x y` | `meet_iff` |
| the predicate `Paid B` of the bridge modules | `ShortcutMeets B (9 * B - 1)` | `paid_iff` |
-/

namespace CollatzConjecture

open Function

/-- `T` and `iter` are the ledger's shortcut step and its iterate under other names. -/
structure IsShortcutCopy (T : ℕ → ℕ) (iter : ℕ → ℕ → ℕ) : Prop where
  /-- The private step is the ledger's step. -/
  step_eq : T = shortcutStep
  /-- The private iterate is the ledger's iterate. -/
  iter_eq : ∀ k n, iter k n = shortcutStep^[k] n

/-- The ledger's own step and iterate, so that a statement about a copy can be read at them. -/
theorem isShortcutCopy_shortcutStep :
    IsShortcutCopy shortcutStep fun k n => shortcutStep^[k] n :=
  ⟨rfl, fun _ _ => rfl⟩

namespace IsShortcutCopy

variable {T : ℕ → ℕ} {iter : ℕ → ℕ → ℕ}

/-- A copy whose iterate steps last, `iter (k + 1) n = T (iter k n)`. -/
theorem of_step_last (hT : T = shortcutStep) (h0 : ∀ n, iter 0 n = n)
    (hs : ∀ k n, iter (k + 1) n = T (iter k n)) : IsShortcutCopy T iter :=
  ⟨hT, fun k n => by rw [eq_iterate_of_succ' h0 hs k n, hT]⟩

/-- A copy whose iterate steps first, `iter (k + 1) n = iter k (T n)`. -/
theorem of_step_first (hT : T = shortcutStep) (h0 : ∀ n, iter 0 n = n)
    (hs : ∀ k n, iter (k + 1) n = iter k (T n)) : IsShortcutCopy T iter :=
  ⟨hT, fun k n => by rw [eq_iterate_of_succ h0 hs k n, hT]⟩

theorem step_apply (h : IsShortcutCopy T iter) (n : ℕ) : T n = shortcutStep n :=
  congrFun h.step_eq n

/-- The private iterate is the iterate of the private step. -/
theorem iter_eq_iterate (h : IsShortcutCopy T iter) (k n : ℕ) : iter k n = T^[k] n := by
  rw [h.iter_eq, h.step_eq]

/-- A label of the ledger's step is a label of the private step. -/
theorem label (h : IsShortcutCopy T iter) {P : ℕ → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) : ∀ n, P n ↔ P (T n) := by
  rw [h.step_eq]
  exact hP

/-- The private step and the ledger's step have the same labels. -/
theorem label_iff (h : IsShortcutCopy T iter) {P : ℕ → Prop} :
    (∀ n, P n ↔ P (T n)) ↔ ∀ n, P n ↔ P (shortcutStep n) := by
  rw [h.step_eq]

/-- Reaching `1` is a label of the private step. -/
theorem reachesOne (h : IsShortcutCopy T iter) : ∀ n, ReachesOne n ↔ ReachesOne (T n) :=
  h.label reachesOne_shortcutStep

/-- Reaching `1` along the private iterate is `ReachesOne`. -/
theorem reach_iff (h : IsShortcutCopy T iter) (n : ℕ) :
    (∃ a : ℕ, iter a n = 1) ↔ ReachesOne n := by
  simp only [h.iter_eq]
  exact (reachesOne_iff_shortcut n).symm

/-- Two orbits of the private iterate intersect exactly when the starts meet. -/
theorem meet_iff (h : IsShortcutCopy T iter) (x y : ℕ) :
    (∃ a b : ℕ, iter a x = iter b y) ↔ ShortcutMeets x y := by
  simp only [h.iter_eq, ShortcutMeets]

/-- **The payment predicate of the bridge modules says that the two arms meet.** Each of its
three alternatives (both arms reach `1`; the arms agree after equally many steps; both arms
meet the orbit of a helper `H`) gives a meeting of `B` and `9 * B - 1`, and a meeting is the
third alternative with the helper `9 * B - 1`. -/
theorem paid_iff (h : IsShortcutCopy T iter) (B : ℕ) :
    (((∃ a : ℕ, iter a B = 1) ∧ (∃ b : ℕ, iter b (9 * B - 1) = 1)) ∨
        (∃ k : ℕ, iter k B = iter k (9 * B - 1)) ∨
        (∃ H a a' b b' : ℕ, iter a B = iter a' H ∧ iter b (9 * B - 1) = iter b' H)) ↔
      ShortcutMeets B (9 * B - 1) := by
  simp only [h.iter_eq]
  constructor
  · rintro (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨k, hk⟩ | ⟨H, a, a', b, b', h₁, h₂⟩)
    · exact ⟨a, b, ha.trans hb.symm⟩
    · exact ⟨k, k, hk⟩
    · exact ShortcutMeets.trans ⟨a, a', h₁⟩ (ShortcutMeets.symm ⟨b, b', h₂⟩)
  · rintro ⟨i, j, hij⟩
    exact Or.inr (Or.inr ⟨9 * B - 1, i, j, 0, 0, hij, rfl⟩)

end IsShortcutCopy

#print axioms isShortcutCopy_shortcutStep
#print axioms IsShortcutCopy.of_step_last
#print axioms IsShortcutCopy.of_step_first
#print axioms IsShortcutCopy.step_apply
#print axioms IsShortcutCopy.iter_eq_iterate
#print axioms IsShortcutCopy.label
#print axioms IsShortcutCopy.label_iff
#print axioms IsShortcutCopy.reachesOne
#print axioms IsShortcutCopy.reach_iff
#print axioms IsShortcutCopy.meet_iff
#print axioms IsShortcutCopy.paid_iff

end CollatzConjecture
