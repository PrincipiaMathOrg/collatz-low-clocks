import Collatz.Community.Ledger.ValuationCutoffGapCore

namespace ValuationWindow3Core

/-- Next staged slice (lean-6a29cc2e5151), valuation cutoff third: pointwise
arithmetic only. Exact constants 90 < 155, gap
65; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 90 < 155 ∧ 155 - 90 = 65 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    90 * k < 155 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 90 * k < 155 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end ValuationWindow3Core
