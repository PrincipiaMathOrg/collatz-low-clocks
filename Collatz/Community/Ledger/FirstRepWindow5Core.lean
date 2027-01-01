import Collatz.Community.Ledger.FirstRepWindow4Core

namespace FirstRepWindow5Core

/-- Next staged slice (lean-0a2c313281e2), first representative fourth: pointwise
arithmetic only. Exact constants 168 < 224, gap
56; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 168 < 224 ∧ 224 - 168 = 56 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    168 * k < 224 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 168 * k < 224 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end FirstRepWindow5Core
