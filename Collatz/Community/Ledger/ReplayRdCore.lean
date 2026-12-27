import Mathlib.Tactic

-- Independent R_d replay, staged core (lean-a6885f87a03b).
-- Exact replay-value arithmetic from the part statement and
-- abstract frontier-monotonicity / hash-pin forms.
-- NOT established: independent replay of R_d/L_d from the
-- hash-pinned pools, m70/r16s4 frontier validation,
-- certificate/hash of open frontier lists, isolation.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.ReplayRdCore

theorem replay_arithmetic :
    14515 < 28759 ∧ 28759 < 57006 ∧ 57006 < 113055 ∧
    957 < 113055 ∧ 6698 < 29464 ∧
    12956 - 6623 = 6333 ∧ 55773 - 27988 = 27785 := by
  norm_num

/-- Frontier monotonicity form: replay counts increasing at
    each depth give the end-to-end increase. -/
theorem frontier_increase {r14 r15 r16 r17 : ℕ}
    (h1 : r14 < r15) (h2 : r15 < r16) (h3 : r16 < r17) :
    r14 < r17 := by omega

/-- Hash-pin form: a pool matching its pinned hash is the
    pinned pool, stated as the valid direction. -/
theorem hash_pin_form {Pool : Type*} (hash : Pool → ℕ)
    (p q : Pool) (h : p = q) : hash p = hash q := by
  rw [h]

/-- Row-split form: pool rows split by label status keep
    the total. -/
theorem row_split {a b n : ℕ} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

end CollatzConjecture.ReplayRdCore
