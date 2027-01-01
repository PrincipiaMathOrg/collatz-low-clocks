import Collatz.Community.Ledger.LowerDistanceWindow4Core

namespace LowerDistanceWindow5Core

/-- Next staged slice (lean-dc3552f33c67), lower distance fourth: pointwise
arithmetic only. Exact constants 186 < 248, gap
62; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 186 < 248 ∧ 248 - 186 = 62 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    186 * k < 248 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 186 * k < 248 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end LowerDistanceWindow5Core
