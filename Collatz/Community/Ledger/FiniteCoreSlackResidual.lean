import Mathlib

/- Finite-core slack residuals (lean-f prep,
   Block landed 5ee63059).
   Consumer: Ellison finite core / slack finite checks:
   residual budget after a window, residual additivity
   over blocks, and residual sign criteria. Abstract
   rational algebra only; no external constant,
   absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackResidual

/-- Residual is nonnegative iff the window fits. -/
theorem residual_nonneg_iff (a x : ℚ) :
    0 ≤ x - a ↔ a ≤ x := by constructor <;> intro h <;> linarith

/-- Residual over two blocks splits additively. -/
theorem residual_add (a b x y : ℚ) :
    (x + y) - (a + b) = (x - a) + (y - b) := by ring

/-- Spending from residual keeps the window in budget. -/
theorem add_le_of_le_residual (a x t : ℚ)
    (h : t ≤ x - a) : a + t ≤ x := by linarith

/-- Residual shrinks as the window total grows. -/
theorem residual_antitone (a b x : ℚ) (h : a ≤ b) :
    x - b ≤ x - a := by linarith

/-- Residual grows with the budget. -/
theorem residual_mono_budget (a x y : ℚ) (h : x ≤ y) :
    x - a ≤ y - a := by linarith

/-- Exact fit means zero residual. -/
theorem residual_eq_zero_iff (a x : ℚ) :
    x - a = 0 ↔ a = x := by constructor <;> intro h <;> linarith

/-- Combined residual bound from block residuals. -/
theorem residual_le (a b x y p q : ℚ)
    (ha : x - a ≤ p) (hb : y - b ≤ q) :
    (x + y) - (a + b) ≤ p + q := by linarith

end Collatz.Community.Ledger.FiniteCoreSlackResidual
