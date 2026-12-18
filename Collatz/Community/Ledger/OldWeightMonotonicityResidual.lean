import Mathlib

namespace CollatzConjecture.OldWeightMonotonicityResidual

/-- Old weight monotonicity residual core (conditional interface):
if `old` is monotone and `y < B = 82 + 288*h`, then `old y ≤ old B`;
strict form under strict monotonicity hypothesis. Identifying
old/merger/residual B is unproved. -/
theorem old_weight_mono {old : ℕ → ℕ} {y h : ℕ}
    (hmono : Monotone old) (hy : y < 82 + 288 * h) :
    old y ≤ old (82 + 288 * h) :=
  hmono hy.le

theorem old_weight_strictMono {old : ℕ → ℕ} {y h : ℕ}
    (hmono : StrictMono old) (hy : y < 82 + 288 * h) :
    old y < old (82 + 288 * h) :=
  hmono hy

theorem residual_form (h : ℕ) : (82 + 288 * h) % 288 = 82 := by omega

end CollatzConjecture.OldWeightMonotonicityResidual
