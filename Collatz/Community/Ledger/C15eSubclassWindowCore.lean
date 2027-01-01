import Collatz.Community.Ledger.C15eSubclassGapCore

namespace C15eSubclassWindowCore

/-- Next staged slice (lean-3215e4798228), c15e subclass: pointwise
arithmetic only. Exact constants 15 < 30, gap
15; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 15 < 30 ∧ 30 - 15 = 15 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    15 * k < 30 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 15 * k < 30 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end C15eSubclassWindowCore
