import Collatz.Community.Ledger.StopSelectiveWindow3Core

namespace StopSelectiveWindow4Core

/-- Next staged slice (lean-0f415db2d669), stop selective fourth: pointwise
arithmetic only. Exact constants 3 < 4, gap
1; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 3 < 4 ∧ 4 - 3 = 1 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    3 * k < 4 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 3 * k < 4 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end StopSelectiveWindow4Core
