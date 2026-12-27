import Collatz.Community.Ledger.FirstRepWindowCore

namespace FirstRepWindow3Core

/-- Next staged slice (lean-0a2c313281e2), first representative third: pointwise
arithmetic only. Exact constants 56 < 112, gap
56; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 56 < 112 ∧ 112 - 56 = 56 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    56 * k < 112 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 56 * k < 112 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end FirstRepWindow3Core
