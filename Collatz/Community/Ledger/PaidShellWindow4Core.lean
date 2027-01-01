import Collatz.Community.Ledger.PaidShellWindow3Core

namespace PaidShellWindow4Core

/-- Next staged slice (lean-3a8195bd4e34), paid shell fourth: pointwise
arithmetic only. Exact constants 57 < 76, gap
19; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 57 < 76 ∧ 76 - 57 = 19 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    57 * k < 76 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 57 * k < 76 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end PaidShellWindow4Core
