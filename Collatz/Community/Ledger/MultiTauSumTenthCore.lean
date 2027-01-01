import Collatz.Community.Ledger.MultiTauSumNinthCore

namespace MultiTauSumTenthCore

/-- Tenth staged slice, multi-tau union
(lean-3cc34ead6b49): sum accounting arithmetic.
Three tau classes e4/e5/e6 summing to `n` bound each
by `n`; baseline 0.470540 scaled by 1000000 is 470540
below 1000000; gain 0.1626 scaled by 10000 is 1626.
Exact union, gain data and identification unproved;
neither open step discharged, Collatz not proved. -/
theorem sum_bounds {a b c n : Nat} (h : a + b + c = n) :
    a ≤ n ∧ b ≤ n ∧ c ≤ n := by omega

theorem scaled : 470540 < 1000000 ∧ 1626 < 10000 ∧
    6 - 4 = 2 := by norm_num

theorem package {a b c n : Nat} (h : a + b + c = n) :
    c ≤ n ∧ 470540 < 1000000 :=
  ⟨(sum_bounds h).2.2, scaled.1⟩

end MultiTauSumTenthCore
