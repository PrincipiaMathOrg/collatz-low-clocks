import Collatz.Community.Ledger.WalletWindow4Core

namespace WalletWindow5Core

/-- Next staged slice (lean-933b0679ad65), wallet H19 H20 fourth: pointwise
arithmetic only. Exact constants 58 < 77, gap
19; a split of a total bounds each part; scaling
by a positive factor preserves the strict bound.
Concrete instantiation, identification and census for
the part remain unproved; neither open step
discharged, Collatz not proved. -/
theorem const_bounds : 58 < 77 ∧ 77 - 58 = 19 := by
  norm_num

theorem split_bounds {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem scaled_bound {k : Nat} (hk : 0 < k) :
    58 * k < 77 * k := by
  nlinarith [const_bounds.1, hk]

theorem package {a b n k : Nat} (h : a + b = n) (hk : 0 < k) :
    a ≤ n ∧ 58 * k < 77 * k :=
  ⟨(split_bounds h).1, scaled_bound hk⟩

end WalletWindow5Core
