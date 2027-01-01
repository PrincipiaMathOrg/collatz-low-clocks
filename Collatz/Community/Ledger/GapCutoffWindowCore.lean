import Collatz.Community.Ledger.GapCutoffGapCore

namespace GapCutoffWindowCore

/-- Next staged slice (lean-057bb53570ac), gap cutoff saving: pointwise
arithmetic only. Exact constants 510 < 1020, gap
510; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 510 < 1020 ∧ 1020 - 510 = 510 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    510 * k < 1020 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 510 * k < 1020 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end GapCutoffWindowCore
