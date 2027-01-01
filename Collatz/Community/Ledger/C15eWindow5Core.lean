import Collatz.Community.Ledger.C15eWindow4Core

namespace C15eWindow5Core

/-- Next staged slice (lean-3215e4798228), c15e subclass fourth: pointwise
arithmetic only. Exact constants 60 < 75, gap
15; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 60 < 75 ∧ 75 - 60 = 15 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    60 * k < 75 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 60 * k < 75 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end C15eWindow5Core
