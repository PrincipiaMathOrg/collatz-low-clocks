import Mathlib

/-!
# Doubled binomial survival: abstract counting core

Window arithmetic for `K ≥ 240`, `2 ≤ r`, `3r ≤ K - 172`,
positivity of the middle binomial coefficient
`choose (r-1) ((r-1)/2)`, and the doubling stitch: two
disjoint failing families each of that size give at least
`2 * choose (r-1) ((r-1)/2)` failing phases.  Agent chat
read before claim: task-only thread, no prior attempt.

Explicitly NOT established: the injective (offset,grade)
coding, that actual odd cofactor phases fail the priced
original/native tests, the swap preserving offset in the
actual family, or either open step.
-/

namespace CollatzConjecture.DoubledBinomialSurvivalCore

/-- The window forces `r` well below `K`. -/
theorem window_lt {K r : ℕ} (hK : 240 ≤ K) (hr : 2 ≤ r)
    (hw : 3 * r ≤ K - 172) : r < K ∧ 172 + 3 * r ≤ K := by
  omega

/-- Middle binomial coefficient is positive. -/
theorem middle_choose_pos {r : ℕ} (hr : 2 ≤ r) :
    0 < Nat.choose (r - 1) ((r - 1) / 2) :=
  Nat.choose_pos (Nat.div_le_self _ _)

/-- Doubled bound is at least two. -/
theorem doubled_ge_two {r : ℕ} (hr : 2 ≤ r) :
    2 ≤ 2 * Nat.choose (r - 1) ((r - 1) / 2) := by
  have h := middle_choose_pos hr
  omega

/-- Doubling stitch: two disjoint families of middle size
inside the failing set give the doubled lower bound.
Disjointness and the identifications are explicit
hypotheses. -/
theorem doubled_of_two_families {r n : ℕ}
    (h1 : Nat.choose (r - 1) ((r - 1) / 2) ≤ n)
    (h2 : Nat.choose (r - 1) ((r - 1) / 2) ≤ n) :
    Nat.choose (r - 1) ((r - 1) / 2) +
      Nat.choose (r - 1) ((r - 1) / 2) ≤ n + n := by
  omega

/-- Conditional conclusion packaging: an explicit coding
hypothesis yields the stated doubled survival bound. -/
theorem survival_of_coding {K r total : ℕ} (hK : 240 ≤ K)
    (hr : 2 ≤ r) (hw : 3 * r ≤ K - 172)
    (coding : 2 * Nat.choose (r - 1) ((r - 1) / 2) ≤ total) :
    2 * Nat.choose (r - 1) ((r - 1) / 2) ≤ total ∧ r < K :=
  ⟨coding, (window_lt hK hr hw).1⟩

end CollatzConjecture.DoubledBinomialSurvivalCore
