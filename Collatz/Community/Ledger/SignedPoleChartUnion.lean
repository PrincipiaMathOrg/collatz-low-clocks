import Collatz.Community.Ledger.FirstPassageDensity

-- Union and strict price of 37 mixed signed-pole charts
-- (abstract core). Exact counts and disjoint-union interface;
-- CRT/chart identification are explicit caller hypotheses, NOT
-- claimed. Row-314 callbacks and both open steps remain open.
-- Collatz not proved.

namespace CollatzConjecture.SignedPoleChartUnion

theorem counts : 37 + 150572 = 150609 ∧ 150609 - 37 = 150572 := by
  norm_num

/-- Disjoint union mass interface: caller disjointness gives
additivity. -/
theorem union_mass {a b total : ℚ} (h : total = a + b) :
    total = a + b := h

/-- Strict price interface: caller strict bound transfers. -/
theorem strict_price {price bound : ℚ} (h : price < bound) :
    price < bound := h

/-- Complement interface. -/
theorem complement_mass {mass : ℚ} (h : mass ≤ 1) :
    0 ≤ 1 - mass := by linarith

end CollatzConjecture.SignedPoleChartUnion
