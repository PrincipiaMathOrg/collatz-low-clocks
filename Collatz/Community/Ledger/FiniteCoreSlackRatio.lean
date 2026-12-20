import Mathlib

/- Finite-core slack ratio bounds (lean-f prep,
   Convex landed f22eb5bd).
   Consumer: Ellison finite core / slack finite checks:
   ratio comparisons for window totals and sizes reduce
   to exact cross-multiplication. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackRatio

/-- Ratio bound by cross-multiplication, positive
    denominator: `a / b ≤ c` iff `a ≤ c * b`. -/
theorem div_le_iff_of_pos (a b c : ℚ) (hb : 0 < b) :
    a / b ≤ c ↔ a ≤ c * b :=
  div_le_iff₀ hb

/-- Ratio lower bound by cross-multiplication. -/
theorem le_div_iff_of_pos (a b c : ℚ) (hb : 0 < b) :
    c ≤ a / b ↔ c * b ≤ a :=
  le_div_iff₀ hb

/-- Comparing two ratios with positive denominators
    reduces to cross-multiplication. -/
theorem div_le_div_iff_of_pos (a b c d : ℚ)
    (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b :=
  by rw [div_le_iff₀ hb, div_mul_eq_mul_div,
      le_div_iff₀ hd]

/-- A ratio is at most one exactly when numerator is
    at most denominator (positive denominator). -/
theorem div_le_one_iff_of_pos (a b : ℚ) (hb : 0 < b) :
    a / b ≤ 1 ↔ a ≤ b := by
  rw [div_le_iff₀ hb, one_mul]

/-- Scaling numerator and denominator by a positive
    factor leaves the ratio unchanged. -/
theorem mul_div_mul_cancel_of_pos (a b w : ℚ)
    (hw : w ≠ 0) :
    (w * a) / (w * b) = a / b :=
  mul_div_mul_left a b hw

/-- Ratio of a sum splits over a common denominator:
    combined window total over size. -/
theorem add_div_eq (a b c : ℚ) :
    (a + b) / c = a / c + b / c :=
  add_div a b c

/-- Monotonicity in the numerator at fixed positive
    denominator. -/
theorem div_le_div_of_le (a b c : ℚ) (hc : 0 < c)
    (h : a ≤ b) :
    a / c ≤ b / c := by
  have h2 : a * c⁻¹ ≤ b * c⁻¹ :=
    mul_le_mul_of_nonneg_right h
      (le_of_lt (inv_pos.mpr hc))
  simpa [div_eq_mul_inv] using h2

end Collatz.Community.Ledger.FiniteCoreSlackRatio
