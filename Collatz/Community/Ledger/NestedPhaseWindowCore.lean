import Collatz.Community.Ledger.NestedPhaseGapCore

namespace NestedPhaseWindowCore

/-- Next staged slice (lean-dfcd95b4ff99), nested phase payments: pointwise
arithmetic only. Exact constants 69 < 138, gap
69; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 69 < 138 ∧ 138 - 69 = 69 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    69 * k < 138 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 69 * k < 138 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end NestedPhaseWindowCore
