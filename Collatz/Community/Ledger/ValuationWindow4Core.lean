import Collatz.Community.Ledger.ValuationWindow3Core

namespace ValuationWindow4Core

/-- Next staged slice (lean-6a29cc2e5151), valuation cutoff fourth: pointwise
arithmetic only. Exact constants 155 < 220, gap
65; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 155 < 220 ∧ 220 - 155 = 65 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    155 * k < 220 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 155 * k < 220 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end ValuationWindow4Core
