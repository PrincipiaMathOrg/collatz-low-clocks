import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.GuardExistentialFiniteCore

namespace CollatzConjecture.GuardExistentialFinite

open Row314CommonRank (Guard)

/-- For `h < 20000`, the existential clause of Guard (`Live314`) never
holds: the clause is exactly
`GuardExistentialFiniteCore.ExistentialClause h` with
`parent h = 82 + 288 * h` unfolded. -/
theorem not_existential_of_lt {h : ℕ} (hh : h < 20000) :
    ¬ ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧
      (3 ^ (g + 8) * w) % 32 = 19 :=
  GuardExistentialFiniteCore.not_existentialClause_of_lt hh

/-- Hence for `h < 20000`, Guard is equivalent to its first two clauses:
`h` avoids the two divisibility exclusions. -/
theorem guard_iff_firstTwo_of_lt {h : ℕ} (hh : h < 20000) :
    Guard h ↔ ¬ (2 ^ 6 ∣ 46 + 162 * h ∨ 2 ^ 7 ∣ 56 + 216 * h) := by
  constructor
  · intro hg hor
    apply hg
    rcases hor with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · intro hfirst hor
    rcases hor with h1 | h2 | hex
    · exact hfirst (Or.inl h1)
    · exact hfirst (Or.inr h2)
    · exact not_existential_of_lt hh hex

end CollatzConjecture.GuardExistentialFinite
