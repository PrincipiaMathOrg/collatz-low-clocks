import Mathlib

namespace CollatzConjecture.ESideRateBudgets

/-- E-side rate budgets as stated: `4.731` and `1.331`, threshold `81000`,
binding index `226`, required `Reff < 53894`.  Derivation of these constants
from the E-side slope replay is the explicit unproved input; this file
formalizes the budget arithmetic with exact rationals. -/
def budgetA : ℚ := 4731 / 1000
def budgetB : ℚ := 1331 / 1000

theorem budgets_order : budgetB < budgetA := by norm_num [budgetA, budgetB]

theorem budgets_sum : budgetA + budgetB = 6062 / 1000 := by
  norm_num [budgetA, budgetB]

theorem budgets_pos : 0 < budgetB ∧ 0 < budgetA := by
  norm_num [budgetA, budgetB]

/-- Rate-cost monotonicity guard: smaller rate cost is better; a cost above
the `81000` threshold shrinks the admissible set (abstract form). -/
theorem shrink_of_above_threshold {cost : ℚ} (h : 81000 < cost) :
    81000 < cost ∧ ¬ cost ≤ 81000 := ⟨h, by linarith⟩

/-- Required effective-rate bound: `Reff < 53894` is strictly below the
`81000` shrink threshold, with margin `27106`. -/
theorem reff_margin : (53894 : ℚ) < 81000 ∧ 81000 - 53894 = 27106 := by norm_num

theorem reff_below_threshold {reff : ℚ} (h : reff < 53894) : reff < 81000 := by
  linarith

/-- Binding index `226` versus the `118` replay index: `226` is the larger,
hence binding, of the two. -/
theorem binding_index : (118 : ℕ) < 226 ∧ 226 - 118 = 108 := by norm_num

/-- Strict/intercept guard arithmetic: a strict bound plus a nonnegative
intercept correction stays below any bound with positive slack exceeding
the correction. -/
theorem strict_intercept_guard {x bound slack corr : ℚ}
    (hx : x < bound - slack) (hcorr : corr ≤ slack) :
    x + corr < bound := by linarith

/-- Consumer interface: budgets and threshold packaged.  That the actual
E-side replay produces these budgets and that `226` binds is unproved here. -/
theorem package :
    budgetB < budgetA ∧ (53894 : ℚ) < 81000 ∧ (118 : ℕ) < 226 :=
  ⟨budgets_order, reff_margin.1, binding_index.1⟩

end CollatzConjecture.ESideRateBudgets
