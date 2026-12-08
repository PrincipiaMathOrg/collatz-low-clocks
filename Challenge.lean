/-
The official statement of the Collatz conjecture, from DeepMind's formal-conjectures:
  FormalConjectures/Wikipedia/CollatzConjecture.lean
  https://github.com/google-deepmind/formal-conjectures (main @ b95b16ced8e2afdb809f0f4ce26f54d78ed680e5, 2026-12-01)

Copied verbatim except for two edits that do not change the statement:
  * `import Mathlib` replaces `public import FormalConjecturesUtil` (and the `module` / `@[expose] public section`
    lines that go with it), so the challenge depends on Mathlib only;
  * the metadata attribute `@[category research open, AMS 11 37]` is dropped (it is defined in FormalConjecturesUtil).
The namespace, the definition `collatzStep` and the theorem `collatz_conjecture` are unchanged.

TRUSTED FILE: `lake comparator` judges `Solution.lean` against this file. Never edit it.
-/
import Mathlib

namespace CollatzConjecture

/--
Consider the following operation on the natural numbers:
If the number is even, divide it by two.
If the number is odd, triple it and add one.
-/
def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

/--
Now form a sequence beginning with any positive integer, where each subsequent term is obtained
by applying the operation defined above to the previous term.
The **Collatz conjecture** states that for any positive integer $n$, there exists a natural number
$m$ such that the $m$-th term of the sequence is 1.
-/
theorem collatz_conjecture (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1 := by
  sorry

end CollatzConjecture
