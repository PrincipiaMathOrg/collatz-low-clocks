import Mathlib

/- Finite-core slack block budgets (lean-f prep,
   Product landed 440c693a).
   Consumer: Ellison finite core / slack finite checks:
   three consecutive blocks combine, excess splits, and
   slack transfers between blocks. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackBlock

/-- Three block totals under their budgets combine. -/
theorem add_add_le (a b c x y z : ℚ)
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) :
    a + b + c ≤ x + y + z := by linarith

/-- Excess of a combined block splits additively. -/
theorem excess_add (a b x y : ℚ) :
    (a + b) - (x + y) = (a - x) + (b - y) := by ring

/-- A nonnegative second block cannot rescue an overrun. -/
theorem le_of_add_le_of_nonneg (a b x : ℚ)
    (hb : 0 ≤ b) (h : a + b ≤ x) : a ≤ x := by linarith

/-- Slack transfers from one block to the next. -/
theorem transfer_le (a b x y t : ℚ)
    (ha : a ≤ x - t) (hb : b ≤ y + t) :
    a + b ≤ x + y := by linarith

/-- Combined budget iff one block fits the remainder. -/
theorem add_le_iff (a b x : ℚ) :
    a + b ≤ x ↔ a ≤ x - b := by constructor <;> intro h <;> linarith

/-- Two-sided block bound from component bounds. -/
theorem add_mem_Icc (a b x y u v : ℚ)
    (ha : x ≤ a) (hb : y ≤ b) (hu : a ≤ u) (hv : b ≤ v) :
    x + y ≤ a + b ∧ a + b ≤ u + v := by constructor <;> linarith

/-- Total excess bound from block excess bounds. -/
theorem excess_le (a b x y p q : ℚ)
    (ha : a - x ≤ p) (hb : b - y ≤ q) :
    (a + b) - (x + y) ≤ p + q := by linarith

end Collatz.Community.Ledger.FiniteCoreSlackBlock
