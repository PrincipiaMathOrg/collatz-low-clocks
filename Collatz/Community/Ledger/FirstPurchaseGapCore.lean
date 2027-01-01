import Collatz.Community.Ledger.FirstPurchaseCountCore

namespace FirstPurchaseGapCore

/-- Next staged slice (lean-90213faf7c88), first purchase window: pointwise
arithmetic only. Exact constants 172 < 397, gap
225; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 172 < 397 ∧ 397 - 172 = 225 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    172 * k < 397 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 172 * k < 397 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end FirstPurchaseGapCore
