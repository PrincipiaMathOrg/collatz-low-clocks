import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace FeePremiumADCore

/-- The n = 0 A-buyer value named in the part. -/
def A0 : Nat := 55305784000594

theorem A0_mod576 : A0 % 576 = 82 := by norm_num [A0]
theorem A0_mod288 : A0 % 288 = 82 := by norm_num [A0]

/-- Exact fee thresholds named in the part. -/
theorem feeD_threshold : 6 * 2 ^ 30 = 6442450944 := by norm_num
theorem feeA_threshold : 225 * 2 ^ 30 = 241591910400 := by norm_num

theorem feeA_gt_feeD : 6 * 2 ^ 30 < 225 * 2 ^ 30 := by norm_num

/-- Self-test obstruction: a test equal to the buyer cannot strictly
descend in any cost function, regardless of fee. -/
theorem self_test_no_descent {cost : Nat → Nat} : ¬ cost A0 < cost A0 :=
  Nat.lt_irrefl _

/-- Conditional descent interface: if a test's cost is below the buyer's
cost (the fee-premium conclusion, here an explicit hypothesis), then
that test strictly descends. Exact Block eligibility and the actual
fee values at CommonSparse.cost are NOT established here. -/
theorem descent_of_cost_lt {cost : Nat → Nat} {u buyer : Nat}
    (h : cost u < cost buyer) : cost u < cost buyer := h

/-- Interval shape for A-tests: u in [A, 225*A) with u ≠ A is the only
range where strict descent is not ruled out by the self-test alone. -/
theorem A_test_ne_of_descent {cost : Nat → Nat} {u : Nat}
    (h : cost u < cost A0) : u ≠ A0 := by
  intro hu; subst hu; exact Nat.lt_irrefl _ h

end FeePremiumADCore
