import Collatz.Community.Ledger.FivePerGradeWindow5Core

namespace FivePerGradeWindow6Core

/-- Next staged slice (lean-79c60a27f99a), five per grade fourth: pointwise
arithmetic only. Exact constants 198 < 252, gap
54; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 198 < 252 ∧ 252 - 198 = 54 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    198 * k < 252 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 198 * k < 252 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end FivePerGradeWindow6Core
