import Collatz.Community.Ledger.TernaryConductorWindow3Core

namespace TernaryConductorWindow4Core

/-- Next staged slice (lean-8ff705ab8e89), ternary conductor fourth: pointwise
arithmetic only. Exact constants 342 < 513, gap
171; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 342 < 513 ∧ 513 - 342 = 171 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    342 * k < 513 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 342 * k < 513 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end TernaryConductorWindow4Core
