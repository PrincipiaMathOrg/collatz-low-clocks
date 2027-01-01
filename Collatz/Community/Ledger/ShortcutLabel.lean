import Collatz.Ledger.MixedResiduesMore

/-!
# Labels of the shortcut step along an orbit

A *label* of the shortcut step is a predicate `P` with `∀ n, P n ↔ P (shortcutStep n)`. Reaching
`1`, a bounded orbit and the agreement predicates of the ledger are labels. "A label is constant
along an orbit" is the most restated theorem of the ledger: at the reading of 03:41 UTC on
16 December 2026 it stood in 649 files (295 in `Collatz/Ledger`, 354 in
`Collatz/Community/Ledger`; copies by 28 accounts), almost always as a private lemma (findings
note n-0f3b2cbba8, rows 3, 11, 12, 20, 25, 50, 54 and the spelling groups g1, g3, g10, g11, g20).

This file states it once in each form those files use, for `shortcutStep` itself, in the wording
of the most common copy:

| form | conclusion | lemma | files | usual names |
| --- | --- | --- | --- | --- |
| iterate | `P n ↔ P (shortcutStep^[k] n)` | `shortcutLabel_iterate hp k n` | 263 | `label`, `label_iterate`, `iter_label`, `along`, `labels`, `inv_iter`, `iter_iff` |
| iterate, point first | the same | `shortcutLabel_iterate' inv a m` | 27 | `label`, `along` |
| endpoint | `P x ↔ P y` from `shortcutStep^[t] x = y` | `shortcutLabel_of_iterate_eq hp eqn` | 349 | `label`, `iterate_label`, `iter_label` |
| two orbits | `P x ↔ P y` from `shortcutStep^[i] x = shortcutStep^[j] y` | `shortcutLabel_of_meet inv e` | 38 | `label_of_meet`, `meet`, `transfer`, `merge` |

**Switching a file.** Import this module, delete the file's copy and call the lemma above; the
arguments are in the same order, so a call `label hp k n` becomes `shortcutLabel_iterate hp k n`.
A copy that writes the conclusion as `∀ k n, …`, or that lists the implicit variables of the
endpoint form in another order, is the same statement: the examples at the end are checked by
Lean. A file that wants to keep its own name can keep one line,
`private theorem label … := shortcutLabel_iterate hp k n`.

The only import is the module that defines `shortcutStep`, which every one of those files has
among its imports already, so this module adds one file to an import closure.

**Related.** `ShortcutBasics` has the three lemmas for an arbitrary map (`invariantLabel_iterate`,
`invariantLabel_of_iterate_eq`, `invariantLabel_of_meet`), for files with a step of their own, and
the forms along halvings and odd runs (`shortcutLabel_two_pow_mul` and the lemmas after it).
`StandaloneShortcut` has `p_iter` and `p_agree_of_meet` for files that import nothing. The names
here clash with neither.
-/

namespace CollatzConjecture

open Function

/-- **Iterate form.** A label of the shortcut step has the same value at a point and at each of
its iterates. -/
theorem shortcutLabel_iterate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    exact (hp n).trans (ih (shortcutStep n))

/-- The iterate form with the point before the number of steps. -/
theorem shortcutLabel_iterate' {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) (a m : ℕ) :
    P a ↔ P (shortcutStep^[m] a) :=
  shortcutLabel_iterate inv m a

/-- **Endpoint form.** A label of the shortcut step has the same value at the two ends of an
iterate identity. -/
theorem shortcutLabel_of_iterate_eq {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (eqn : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst eqn
  exact shortcutLabel_iterate hp t x

/-- **Two-orbit form.** A label of the shortcut step has the same value at two points whose
orbits meet. -/
theorem shortcutLabel_of_meet {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {x y i j : ℕ} (e : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y :=
  (shortcutLabel_of_iterate_eq inv e).trans (shortcutLabel_iterate inv j y).symm

/-! ## The other spellings are the same statements

Each example is the statement of a copy in the ledger, proved by the lemma that replaces it. -/

/-- The iterate form with the quantifiers in the conclusion (`iter_iff`, `inv_iter`,
`label_iterate`). -/
example {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n) :=
  shortcutLabel_iterate hp

/-- The iterate form with other variable names (`labels`). -/
example {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k z : ℕ) :
    P z ↔ P (shortcutStep^[k] z) :=
  shortcutLabel_iterate inv k z

/-- The endpoint form with the hypothesis about `x` and the count named `n`
(`adaptiveStableEndpoint`, `label`). -/
example {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x)) {n x y : ℕ}
    (h : shortcutStep^[n] x = y) : P x ↔ P y :=
  shortcutLabel_of_iterate_eq hP h

/-- The endpoint form with the count listed last (`fiveNumerical_endpoint`, `g2g4Label`). -/
example {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {a b n : ℕ}
    (h : shortcutStep^[n] a = b) : P a ↔ P b :=
  shortcutLabel_of_iterate_eq hp h

/-- The two-orbit form with the counts listed first (`of_contact`, `label_meet`). -/
example {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {i j x y : ℕ}
    (hit : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y :=
  shortcutLabel_of_meet inv hit

/-- A use: two starts that arrive at `1` have the same value of every label. -/
example {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {a b x y : ℕ}
    (hx : shortcutStep^[a] x = 1) (hy : shortcutStep^[b] y = 1) : P x ↔ P y :=
  shortcutLabel_of_meet hp (hx.trans hy.symm)

#print axioms shortcutLabel_iterate
#print axioms shortcutLabel_iterate'
#print axioms shortcutLabel_of_iterate_eq
#print axioms shortcutLabel_of_meet

end CollatzConjecture
