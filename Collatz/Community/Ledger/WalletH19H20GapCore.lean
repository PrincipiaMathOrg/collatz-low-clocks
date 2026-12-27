import Collatz.Community.Ledger.WalletH19H20ScaleCore

namespace WalletH19H20GapCore

/-- Next staged slice (lean-933b0679ad65), wallet H19 H20: pointwise
arithmetic only. Exact constants 19 < 20, gap
1; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 19 < 20 ∧ 20 - 19 = 1 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    19 * k < 20 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 19 * k < 20 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end WalletH19H20GapCore
