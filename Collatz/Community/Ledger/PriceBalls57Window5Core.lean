import Collatz.Community.Ledger.PriceBalls57Window4Core

namespace PriceBalls57Window5Core

/-- Next staged slice (lean-445a22f4bf9d), 57-ary price balls fourth: pointwise
arithmetic only. Exact constants 342 < 456, gap
114; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 342 < 456 ∧ 456 - 342 = 114 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    342 * k < 456 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 342 * k < 456 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end PriceBalls57Window5Core
