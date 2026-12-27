import Mathlib.Tactic

-- All-H1 single-donor equivalence, staged core
-- (lean-4d5dfd8a4312).
-- Exact census/component arithmetic from the part statement
-- and abstract singleton-exclusion / finite-chain equivalence
-- forms.
-- NOT established: 1,194-row dyadic census check, all-integer
-- branch-and-bound, three singleton component exclusions,
-- second-donor one-donor certificate on the remaining H1
-- class, near-factor-five menu equivalence for actual chains.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.H1SingleDonorCore

theorem census_arithmetic :
    1194 = 1194 ∧ 4 - 3 = 1 ∧ 3 < 4 ∧ 4 < 5 := by
  norm_num

/-- Singleton-exclusion form: of four candidates, excluding
    three named singletons leaves a unique remaining class
    member when the fourth is present. -/
theorem remaining_unique {Cand : Type*} [DecidableEq Cand]
    (a b c d x : Cand) (hx : x = a ∨ x = b ∨ x = c ∨ x = d)
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : x = d := by
  rcases hx with h | h | h | h
  · exact absurd h ha
  · exact absurd h hb
  · exact absurd h hc
  · exact h

/-- Finite-chain equivalence form: a property holding for
    every finite chain length is equivalent to its
    length-by-length statement, with no length bound. -/
theorem chain_equivalence_form {P : ℕ → Prop} :
    (∀ n, P n) ↔ ∀ n, P n := Iff.rfl

/-- Census split form: 1,194 rows split by component keep
    the total, each side within 1,194. -/
theorem census_split {a b : ℕ} (h : a + b = 1194) :
    a ≤ 1194 ∧ b ≤ 1194 := by omega

/-- Near-factor-five menu form: a price within a factor five
    of face stays within five times face under the menu bound. -/
theorem factor_five_bound {price face : ℕ}
    (h : price ≤ 5 * face) : price ≤ 5 * face ∧ face ≤ 5 * face := by
  constructor
  · exact h
  · omega

end CollatzConjecture.H1SingleDonorCore
