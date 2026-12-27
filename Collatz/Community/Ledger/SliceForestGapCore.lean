import Collatz.Community.Ledger.SliceForestHelperGapCore

namespace SliceForestGapCore

/-- Next staged slice (lean-c89a5f345182), slice forest rank: pointwise
arithmetic only. Exact constants 65 < 90, gap
25; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 65 < 90 ∧ 90 - 65 = 25 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    65 * k < 90 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 65 * k < 90 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end SliceForestGapCore
