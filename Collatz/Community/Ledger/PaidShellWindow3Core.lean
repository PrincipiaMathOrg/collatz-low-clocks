import Collatz.Community.Ledger.PaidShellGapCore

namespace PaidShellWindow3Core

/-- Next staged slice (lean-3a8195bd4e34), paid shell third: pointwise
arithmetic only. Exact constants 38 < 57, gap
19; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 38 < 57 ∧ 57 - 38 = 19 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    38 * k < 57 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 38 * k < 57 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end PaidShellWindow3Core
