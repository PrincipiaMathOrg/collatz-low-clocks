import Collatz.Community.Ledger.WiderFPoolGapCore

namespace WiderFPoolWindow3Core

/-- Next staged slice (lean-89ee5620bf04), wider F pool third: pointwise
arithmetic only. Exact constants 48 < 72, gap
24; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 48 < 72 ∧ 72 - 48 = 24 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    48 * k < 72 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 48 * k < 72 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end WiderFPoolWindow3Core
