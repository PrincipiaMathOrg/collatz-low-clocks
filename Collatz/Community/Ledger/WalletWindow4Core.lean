import Collatz.Community.Ledger.WalletWindow3Core

namespace WalletWindow4Core

/-- Next staged slice (lean-933b0679ad65), wallet H19 H20 fourth: pointwise
arithmetic only. Exact constants 39 < 58, gap
19; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 39 < 58 ∧ 58 - 39 = 19 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    39 * k < 58 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 39 * k < 58 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end WalletWindow4Core
