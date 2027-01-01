import Collatz.Community.Ledger.SparseBlockWindow3Core

namespace SparseBlockWindow4Core

/-- Next staged slice (lean-74da7f9ffee7), sparse block fourth: pointwise
arithmetic only. Exact constants 52 < 78, gap
26; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 52 < 78 ∧ 78 - 52 = 26 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    52 * k < 78 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 52 * k < 78 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end SparseBlockWindow4Core
