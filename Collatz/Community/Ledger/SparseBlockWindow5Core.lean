import Collatz.Community.Ledger.SparseBlockWindow4Core

namespace SparseBlockWindow5Core

/-- Next staged slice (lean-74da7f9ffee7), sparse block fourth: pointwise
arithmetic only. Exact constants 78 < 104, gap
26; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 78 < 104 ∧ 104 - 78 = 26 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    78 * k < 104 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 78 * k < 104 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end SparseBlockWindow5Core
