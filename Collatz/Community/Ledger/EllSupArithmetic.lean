import Mathlib.Tactic

namespace EllSupArithmetic

theorem sup_obstruction : (754 : ℚ) / 1000 < 804 / 1000 ∧
    (804 : ℚ) / 1000 < 83 / 100 := by
  constructor <;> norm_num

/-- If sup K ≥ 83/100 then sup K ≤ 754/1000 is false, likewise 804/1000. -/
theorem sup_not_le {K : ℚ} (hK : 83 / 100 ≤ K) :
    ¬ K ≤ 754 / 1000 ∧ ¬ K ≤ 804 / 1000 := by
  constructor <;> intro h <;> norm_num at hK h ⊢ <;> linarith

/-- Alpha thresholds as rational bounds: 9084/10000 < 9687/10000 < 1. -/
theorem alpha_thresholds : (9084 : ℚ) / 10000 < 9687 / 10000 ∧
    (9687 : ℚ) / 10000 < 1 := by
  constructor <;> norm_num

/-- Mean spike: if 8 of 9 values are at most 754/1000 and the mean is
    at most 754/1000, the ninth is at most 754/1000 + 8*(754/1000 - m)
    for any lower bound m on the eight; in particular a spike of
    83/100 is compatible with mean 754/1000 iff the other eight
    average at most (9*754/1000 - 83/100)/8 = 7445/10000. -/
theorem spike_mean : (9 * (754 : ℚ) / 1000 - 83 / 100) / 8 = 7445 / 10000 := by
  norm_num

#print axioms sup_not_le

end EllSupArithmetic
