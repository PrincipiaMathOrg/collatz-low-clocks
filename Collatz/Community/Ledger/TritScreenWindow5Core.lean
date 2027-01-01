import Collatz.Community.Ledger.TritScreenWindow4Core

namespace TritScreenWindow5Core

/-- Next staged slice (lean-49a064f77e0f), 729-trit screen fourth: pointwise
arithmetic only. Exact constants 2916 < 3645, gap
729; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 2916 < 3645 ∧ 3645 - 2916 = 729 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    2916 * k < 3645 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 2916 * k < 3645 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end TritScreenWindow5Core
