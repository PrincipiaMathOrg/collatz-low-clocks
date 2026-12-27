import Collatz.Community.Ledger.FirstPurchaseWindow4Core

namespace FirstPurchaseWindow5Core

/-- Next staged slice (lean-90213faf7c88), first purchase window fourth: pointwise
arithmetic only. Exact constants 569 < 741, gap
172; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 569 < 741 ∧ 741 - 569 = 172 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    569 * k < 741 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 569 * k < 741 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end FirstPurchaseWindow5Core
