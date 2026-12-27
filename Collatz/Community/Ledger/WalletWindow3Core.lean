import Collatz.Community.Ledger.WalletH19H20GapCore

namespace WalletWindow3Core

/-- Next staged slice (lean-933b0679ad65), wallet H19 H20 third: pointwise
arithmetic only. Exact constants 20 < 39, gap
19; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 20 < 39 ∧ 39 - 20 = 19 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    20 * k < 39 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 20 * k < 39 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end WalletWindow3Core
