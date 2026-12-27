import Collatz.Community.Ledger.WiderFPoolNinthCore

namespace WiderFPoolTenthCore

/-- Tenth staged slice, wider F pool (lean-89ee5620bf04):
accounting arithmetic. Three-helper overlap split of a
pool `a + b + c = n` bounds each class by `n`; estimate
0.6338 scaled by 10000 is 6338 below 10000; depth 24
exceeds three helpers by 21. Checker, exact mass, price
and identification unproved; neither open step
discharged, Collatz not proved. -/
theorem pool_bounds {a b c n : Nat} (h : a + b + c = n) :
    a ≤ n ∧ b ≤ n ∧ c ≤ n := by omega

theorem estimate_scaled : 6338 < 10000 ∧ 24 - 3 = 21 := by
  norm_num

theorem package {a b c n : Nat} (h : a + b + c = n) :
    a ≤ n ∧ 6338 < 10000 :=
  ⟨(pool_bounds h).1, estimate_scaled.1⟩

end WiderFPoolTenthCore
