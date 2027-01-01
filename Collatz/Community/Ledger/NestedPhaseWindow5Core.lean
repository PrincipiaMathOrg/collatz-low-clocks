import Collatz.Community.Ledger.NestedPhaseWindow4Core

namespace NestedPhaseWindow5Core

/-- Next staged slice (lean-dfcd95b4ff99), nested phase fourth: pointwise
arithmetic only. Exact constants 276 < 345, gap
69; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 276 < 345 ∧ 345 - 276 = 69 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    276 * k < 345 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 276 * k < 345 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end NestedPhaseWindow5Core
