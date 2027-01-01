import Collatz.Community.Ledger.WiderFPoolWindow4Core

namespace WiderFPoolWindow5Core

/-- Next staged slice (lean-89ee5620bf04), wider F pool fourth: pointwise
arithmetic only. Exact constants 96 < 120, gap
24; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 96 < 120 ∧ 120 - 96 = 24 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    96 * k < 120 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 96 * k < 120 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end WiderFPoolWindow5Core
