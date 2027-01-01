import Collatz.Community.Ledger.TritScreenGapCore

namespace TritScreenWindow3Core

/-- Next staged slice (lean-49a064f77e0f), 729-trit screen third: pointwise
arithmetic only. Exact constants 1458 < 2187, gap
729; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 1458 < 2187 ∧ 2187 - 1458 = 729 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    1458 * k < 2187 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 1458 * k < 2187 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end TritScreenWindow3Core
