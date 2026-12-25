import Collatz.Community.Ledger.Ray40EndpointDoorCounts

-- Sharp 2/5/4 even-step thresholds, three 1958 charts
-- (abstract core). Exact measure-bound and budget arithmetic;
-- Haar-measure / chart identification are explicit caller
-- hypotheses, NOT claimed. Row-314 callbacks and both open
-- steps remain open. Collatz not proved.

namespace CollatzConjecture.SharpEvenStepThresholds

theorem measure_bounds :
    (69 : ℚ) / 1000 < 161 / 1000 ∧
    (161 : ℚ) / 1000 < 177 / 1000 ∧
    (177 : ℚ) / 1000 < 1 / 5 := by norm_num

theorem measure_sum :
    (69 : ℚ) / 1000 + 161 / 1000 + 177 / 1000 = 407 / 1000 := by
  norm_num

/-- Forward-even budgets 1,4,3 sit exactly one below the sharp
budgets 2,5,4. -/
theorem budget_pairs :
    1 + 1 = 2 ∧ 4 + 1 = 5 ∧ 3 + 1 = 4 := by norm_num

/-- Union-bound interface: three caller measure bounds sum to
the stated total bound. -/
theorem union_bound {a b c : ℚ}
    (ha : a < 69 / 1000) (hb : b < 161 / 1000)
    (hc : c < 177 / 1000) : a + b + c < 407 / 1000 := by
  linarith

/-- Smaller-budget exclusion interface: caller sharpness at
budget B rules out receipts at any smaller budget. -/
theorem smaller_excluded {receipt : ℕ → Prop} {B : ℕ}
    (h : ∀ b, b < B → ¬ receipt b) {b : ℕ} (hb : b < B) :
    ¬ receipt b := h b hb

end CollatzConjecture.SharpEvenStepThresholds
