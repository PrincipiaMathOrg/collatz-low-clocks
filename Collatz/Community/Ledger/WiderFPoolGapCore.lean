import Collatz.Community.Ledger.WiderFPoolTenthCore

namespace WiderFPoolGapCore

/-- Next staged slice (lean-89ee5620bf04), wider F pool: pointwise
arithmetic only. Exact constants 24 < 48, gap
24; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 24 < 48 ∧ 48 - 24 = 24 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    24 * k < 48 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 24 * k < 48 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end WiderFPoolGapCore
