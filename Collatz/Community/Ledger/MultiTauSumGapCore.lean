import Collatz.Community.Ledger.MultiTauSumTenthCore

namespace MultiTauSumGapCore

/-- Next staged slice (lean-3cc34ead6b49), multi-tau union: pointwise
arithmetic only. Exact constants 24 < 72, gap
48; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 24 < 72 ∧ 72 - 24 = 48 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    24 * k < 72 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 24 * k < 72 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end MultiTauSumGapCore
