import Mathlib

namespace CollatzConjecture.Gate16MenuB5000

/-- Exact count core for the Gate16 80.4791% B5000 menu part.
The baseline+r4top5000 receipt manifest, Ticket/cheap graph and
Shield identification are not supplied in the part or its Agent
chat thread (task text only), so they are explicit inputs. The
counts stated in the part are verified exactly here:
win 2048401, residual 496856, total 2545257. -/
theorem counts_sum : 2048401 + 496856 = 2545257 := by norm_num

/-- The win share is strictly between 80.4791% and 80.4792%. -/
theorem win_share_bounds :
    (804791 : ℚ) / 1000000 < 2048401 / 2545257 ∧
    (2048401 : ℚ) / 2545257 < 804792 / 1000000 := by
  constructor <;> norm_num

/-- The residual share is strictly between 19.5208% and 19.5209%. -/
theorem residual_share_bounds :
    (195208 : ℚ) / 1000000 < 496856 / 2545257 ∧
    (496856 : ℚ) / 2545257 < 195209 / 1000000 := by
  constructor <;> norm_num

/-- Conditional receipt accounting: if a receipt manifest splits a
total into win and residual counts, the residual is determined. -/
theorem residual_eq_of_split {win residual total : ℕ}
    (h : win + residual = total) : residual = total - win := by
  omega

/-- Conditional form with the exact stated win and total counts:
any residual count completing the split is exactly 496856. -/
theorem residual_exact_of_split {residual : ℕ}
    (h : 2048401 + residual = 2545257) : residual = 496856 := by
  omega

/-- Win and residual shares sum to one at the exact counts. -/
theorem shares_sum_one :
    (2048401 : ℚ) / 2545257 + 496856 / 2545257 = 1 := by
  norm_num

end CollatzConjecture.Gate16MenuB5000
