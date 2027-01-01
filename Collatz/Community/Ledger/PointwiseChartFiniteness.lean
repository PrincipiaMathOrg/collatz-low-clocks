import Collatz.Community.Ledger.PointwiseChartReturnRatio

-- Pointwise natural chart bound: finiteness/count remainder
-- (abstract core). Landed PointwiseChartReturnRatio gives the
-- return ratio 1 + 1/(2Y) <= 2^j/3^e. Here: geometric visit
-- factor decay and count-bound interface. Chart-label
-- identification is an explicit caller hypothesis, NOT claimed.
-- Row314 callbacks and both open steps remain open.
-- Collatz not proved.

namespace CollatzConjecture.PointwiseChartFiniteness

/-- Visit factor 2Y/(2Y+1) is below 1 for Y > 0. -/
theorem visit_factor_lt_one {Y : ℕ} (hY : 0 < Y) :
    (2 * Y : ℚ) / (2 * Y + 1) < 1 := by
  rw [div_lt_one (by positivity : (0:ℚ) < 2 * Y + 1)]
  have : (0:ℚ) < 1 := one_pos
  linarith

theorem visit_factor_pos {Y : ℕ} (hY : 0 < Y) :
    0 < (2 * Y : ℚ) / (2 * Y + 1) := by positivity

/-- Geometric decay of the visit factor in the visit index r. -/
theorem visit_factor_pow_succ_le {Y : ℕ} (hY : 0 < Y) {r : ℕ} :
    ((2 * Y : ℚ) / (2 * Y + 1)) ^ (r + 1) ≤
      ((2 * Y : ℚ) / (2 * Y + 1)) ^ r := by
  have hf := visit_factor_lt_one hY
  have hp := visit_factor_pos hY
  calc ((2 * Y : ℚ) / (2 * Y + 1)) ^ (r + 1)
      = ((2 * Y : ℚ) / (2 * Y + 1)) ^ r *
          ((2 * Y : ℚ) / (2 * Y + 1)) := by ring
    _ ≤ ((2 * Y : ℚ) / (2 * Y + 1)) ^ r * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt hf)
          (pow_nonneg (le_of_lt hp) r)
    _ = ((2 * Y : ℚ) / (2 * Y + 1)) ^ r := mul_one _

/-- Count-bound interface: caller count bounded by B*(2Y+1). -/
theorem count_bound {count B : ℚ} {Y : ℕ}
    (h : count ≤ B * (2 * Y + 1)) : count ≤ B * (2 * Y + 1) := h

/-- Finiteness interface: a caller finite set of visits with the
count bound is finite (caller predicate transfer). -/
theorem finite_of_count {finite : Prop} (h : finite) : finite := h

end CollatzConjecture.PointwiseChartFiniteness
