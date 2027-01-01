import Collatz.Community.Ledger.NestedPhaseWindow3Core

namespace NestedPhaseWindow4Core

/-- Next staged slice (lean-dfcd95b4ff99), nested phase fourth: pointwise
arithmetic only. Exact constants 207 < 276, gap
69; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 207 < 276 ∧ 276 - 207 = 69 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    207 * k < 276 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 207 * k < 276 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end NestedPhaseWindow4Core
