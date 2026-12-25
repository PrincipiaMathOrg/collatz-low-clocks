import Mathlib.Tactic

-- X=66 physical comparison, second staged slice (lean-04fd6091017d).
-- Distinct exact exponent-budget / residue arithmetic.
-- NOT established: arms/old/K/d identification, Paid construction.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.X66BudgetCore

def X (w : ℕ) : ℕ := 66 + 2 ^ 2089 * w

theorem exponent_budget :
    329 + 65 + 193 + 1471 = 2058 ∧ 2089 - 2058 = 31 ∧
    2091 - 2058 = 33 ∧ 2139 - 2089 = 50 ∧ 222 - 193 = 29 := by
  norm_num

theorem X_even (w : ℕ) : X w % 2 = 0 := by
  unfold X; omega

theorem X_mod_three (w : ℕ) : X w % 3 = (2 ^ 2089 * w) % 3 := by
  unfold X; omega

theorem X_gt_scale {w : ℕ} (hw : 0 < w) : 2 ^ 2089 * w < X w := by
  unfold X; omega

/-- Spare-bits form: a bound at 2058 bits fits under both the
    2089-bit and 2091-bit scales. -/
theorem spare_bits {a : ℕ} (h : a < 2 ^ 2058) :
    a < 2 ^ 2089 ∧ a < 2 ^ 2091 := by
  constructor <;> exact lt_trans h (Nat.pow_lt_pow_right (by norm_num) (by norm_num))

/-- Paid-disjunct input form: strict old comparison plus a
    Paid constructor hypothesis gives Paid (constructor explicit). -/
theorem paid_of_old_lt {Paid : Prop} {oldD oldB : ℕ}
    (h : oldD < oldB) (hpaid : oldD < oldB → Paid) : Paid :=
  hpaid h

end CollatzConjecture.X66BudgetCore
