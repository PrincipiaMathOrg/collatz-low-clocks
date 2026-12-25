import Mathlib

/- Finite-core slack spreads (lean-f prep,
   do-not-submit until FiniteCoreSlackMean lands).
   Consumer: Ellison finite core / slack finite checks:
   spread between window totals, spread additivity over
   blocks, and endpoint recovery. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackSpread

/-- Spread is nonnegative when the right value dominates. -/
theorem spread_nonneg (a b : ℚ) (h : a ≤ b) :
    0 ≤ b - a := by linarith

/-- Spread splits over an intermediate value. -/
theorem spread_add (a b c : ℚ) :
    c - a = (b - a) + (c - b) := by ring

/-- Equal values have zero spread. -/
theorem spread_self (a : ℚ) : a - a = 0 := by ring

/-- Recovering the right endpoint from spread. -/
theorem add_spread (a b : ℚ) : a + (b - a) = b := by ring

/-- Spread is monotone in the right endpoint. -/
theorem spread_mono_right (a b c : ℚ) (h : b ≤ c) :
    b - a ≤ c - a := by linarith

/-- Spread is antitone in the left endpoint. -/
theorem spread_anti_left (a b c : ℚ) (h : a ≤ b) :
    c - b ≤ c - a := by linarith

/-- Two spreads bound the combined spread. -/
theorem spread_le_add (a b c p q : ℚ)
    (hp : b - a ≤ p) (hq : c - b ≤ q) :
    c - a ≤ p + q := by linarith

end Collatz.Community.Ledger.FiniteCoreSlackSpread
