import Mathlib

/- Finite-core slack product bounds (lean-f prep,
   Ratio landed 07d0b7f1).
   Consumer: Ellison finite core / slack finite checks:
   nonnegative window factors multiply bounds exactly.
   Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackProduct

/-- Product of nonnegative bounds: if `0 ≤ a ≤ b` and
    `0 ≤ c ≤ d` then `a * c ≤ b * d`. -/
theorem mul_le_mul_of_nonneg (a b c d : ℚ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b)
    (hcd : c ≤ d) :
    a * c ≤ b * d :=
  mul_le_mul hab hcd hc (le_trans ha hab)

/-- Scaling a bound by a nonnegative factor preserves
    the bound. -/
theorem mul_le_mul_left_of_nonneg (a b w : ℚ)
    (hw : 0 ≤ w) (h : a ≤ b) :
    w * a ≤ w * b :=
  mul_le_mul_of_nonneg_left h hw

/-- Scaling a bound on the right by a nonnegative
    factor preserves the bound. -/
theorem mul_le_mul_right_of_nonneg (a b w : ℚ)
    (hw : 0 ≤ w) (h : a ≤ b) :
    a * w ≤ b * w :=
  mul_le_mul_of_nonneg_right h hw

/-- A product of nonnegative factors is nonnegative. -/
theorem mul_nonneg_of_nonneg (a b : ℚ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    0 ≤ a * b :=
  mul_nonneg ha hb

/-- If a nonnegative factor is at most one, scaling a
    nonnegative value by it does not increase it. -/
theorem mul_le_of_le_one (a w : ℚ) (ha : 0 ≤ a)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    w * a ≤ a := by
  have h : w * a ≤ 1 * a :=
    mul_le_mul_of_nonneg_right hw1 ha
  simpa using h

/-- If a factor is at least one, scaling a nonnegative
    value by it does not decrease it. -/
theorem le_mul_of_one_le (a w : ℚ) (ha : 0 ≤ a)
    (hw : 1 ≤ w) :
    a ≤ w * a := by
  have h : 1 * a ≤ w * a :=
    mul_le_mul_of_nonneg_right hw ha
  simpa using h

/-- Product distributes over a split total: combined
    window scaled factor by factor. -/
theorem mul_add_eq (a b w : ℚ) :
    w * (a + b) = w * a + w * b :=
  mul_add w a b

end Collatz.Community.Ledger.FiniteCoreSlackProduct
