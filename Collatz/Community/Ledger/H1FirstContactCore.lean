import Mathlib

/-!
First isolated independent H1 contact at raw clock 23:
concrete exception and classification assembly.

Source part `lean-1f2b2a566086`. Agent chat advice followed:
the classification is `B = 82 + 576 * q`, shortcut map `T`,
`i, j ≤ 23`, `T^i B = T^j (9 * B - 1)` implies
`(i = j ∧ 16 ≤ i)` or `(q = 0 ∧ i = 4 ∧ j = 23)`, with the
isolated hit value `47`; the prior holder exact-recomputed
all residue classes and released over kernel-checker cost.

This file proves, with the shortcut map defined here:
* the concrete exception: `T^[4] 82 = 47` and
  `T^[23] (9 * 82 - 1) = T^[23] 737 = 47`, so the
  unequal-speed contact at `(q, i, j) = (0, 4, 23)` is real;
* the synchronized tail from the exception: both sides agree
  at every later equal offset;
* classification assembly: under the explicit hypothesis
  that every contact with `i, j ≤ 23` is either synchronized
  (`i = j`, `16 ≤ i`) or the exception, any unequal-speed
  contact with `i, j ≤ 23` is exactly `(0, 4, 23)`, and any
  contact with `i, j ≤ 22` and `i ≠ j` is impossible;
* clock arithmetic: `23` is the first clock at which the
  exception can occur, since `j = 23` exactly.

NOT established here: the full classification over all `q`
(the residue-class certificate), the H1/buyer identification,
or that `T` here matches the project's shortcut definition
beyond the stated formula. Those are explicit hypotheses.
Neither open Collatz step is discharged.
-/

namespace CollatzConjecture.H1FirstContactCore

/-- Shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Left side of the exception: `T^4 82 = 47`. -/
theorem exception_left : T^[4] 82 = 47 := by decide

/-- Right side of the exception: `T^23 737 = 47`. -/
theorem exception_right : T^[23] 737 = 47 := by decide

/-- The exception contact is real at `(q, i, j) = (0, 4, 23)`. -/
theorem exception_contact :
    T^[4] (82 + 576 * 0) = T^[23] (9 * (82 + 576 * 0) - 1) := by
  decide

/-- After the exception, both sides stay synchronized. -/
theorem exception_tail (k : ℕ) :
    T^[4 + k] 82 = T^[23 + k] 737 := by
  rw [add_comm 4 k, add_comm 23 k, Function.iterate_add_apply,
    Function.iterate_add_apply, exception_left, exception_right]

/-- Classification assembly: under the explicit classification
hypothesis, unequal-speed contacts at clocks `≤ 23` are
exactly the exception. -/
theorem unequal_speed_only_exception
    (hclass : ∀ q i j : ℕ, i ≤ 23 → j ≤ 23 →
      T^[i] (82 + 576 * q) = T^[j] (9 * (82 + 576 * q) - 1) →
      (i = j ∧ 16 ≤ i) ∨ (q = 0 ∧ i = 4 ∧ j = 23))
    {q i j : ℕ} (hi : i ≤ 23) (hj : j ≤ 23) (hne : i ≠ j)
    (h : T^[i] (82 + 576 * q) = T^[j] (9 * (82 + 576 * q) - 1)) :
    q = 0 ∧ i = 4 ∧ j = 23 := by
  rcases hclass q i j hi hj h with ⟨hij, -⟩ | hexc
  · exact absurd hij hne
  · exact hexc

/-- No unequal-speed contact at clocks `≤ 22` under the same
hypothesis: the exception needs `j = 23`. -/
theorem no_unequal_speed_le22
    (hclass : ∀ q i j : ℕ, i ≤ 23 → j ≤ 23 →
      T^[i] (82 + 576 * q) = T^[j] (9 * (82 + 576 * q) - 1) →
      (i = j ∧ 16 ≤ i) ∨ (q = 0 ∧ i = 4 ∧ j = 23))
    {q i j : ℕ} (hi : i ≤ 22) (hj : j ≤ 22) (hne : i ≠ j) :
    T^[i] (82 + 576 * q) ≠ T^[j] (9 * (82 + 576 * q) - 1) := by
  intro h
  have hexc := unequal_speed_only_exception hclass
    (by omega) (by omega) hne h
  omega

/-- Synchronized contacts need clock at least 16 under the
classification hypothesis when `q ≠ 0`. -/
theorem synchronized_clock_ge16
    (hclass : ∀ q i j : ℕ, i ≤ 23 → j ≤ 23 →
      T^[i] (82 + 576 * q) = T^[j] (9 * (82 + 576 * q) - 1) →
      (i = j ∧ 16 ≤ i) ∨ (q = 0 ∧ i = 4 ∧ j = 23))
    {q i : ℕ} (hi : i ≤ 23) (hq : q ≠ 0)
    (h : T^[i] (82 + 576 * q) = T^[i] (9 * (82 + 576 * q) - 1)) :
    16 ≤ i := by
  rcases hclass q i i hi hi h with ⟨-, h16⟩ | ⟨hq0, -, -⟩
  · exact h16
  · exact absurd hq0 hq

end CollatzConjecture.H1FirstContactCore
