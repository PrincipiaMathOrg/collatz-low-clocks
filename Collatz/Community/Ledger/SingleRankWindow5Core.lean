import Collatz.Community.Ledger.SingleRankWindow4Core

namespace SingleRankWindow5Core

/-- Next staged slice (lean-325dcc038c29), single-rank fourth: pointwise
arithmetic only. Exact constants 195 < 253, gap
58; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 195 < 253 ∧ 253 - 195 = 58 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    195 * k < 253 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 195 * k < 253 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end SingleRankWindow5Core
