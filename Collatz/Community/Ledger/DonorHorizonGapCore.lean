import Collatz.Community.Ledger.DonorHorizonWindowCore

namespace DonorHorizonGapCore

/-- Next staged slice (lean-37dc3911322d), donor horizon classes: pointwise
arithmetic only. Exact constants 370 < 740, gap
370; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 370 < 740 ∧ 740 - 370 = 370 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    370 * k < 740 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 370 * k < 740 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end DonorHorizonGapCore
