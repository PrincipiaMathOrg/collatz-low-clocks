import Collatz.Community.Ledger.DonorHorizonWindow4Core

namespace DonorHorizonWindow5Core

/-- Next staged slice (lean-37dc3911322d), donor horizon fourth: pointwise
arithmetic only. Exact constants 1480 < 1850, gap
370; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 1480 < 1850 ∧ 1850 - 1480 = 370 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    1480 * k < 1850 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 1480 * k < 1850 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end DonorHorizonWindow5Core
