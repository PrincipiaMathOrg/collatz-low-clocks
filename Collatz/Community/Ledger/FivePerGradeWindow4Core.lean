import Collatz.Community.Ledger.FivePerGradeWindow3Core

namespace FivePerGradeWindow4Core

/-- Next staged slice (lean-79c60a27f99a), five per grade fourth: pointwise
arithmetic only. Exact constants 90 < 144, gap
54; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 90 < 144 ∧ 144 - 90 = 54 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    90 * k < 144 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 90 * k < 144 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end FivePerGradeWindow4Core
