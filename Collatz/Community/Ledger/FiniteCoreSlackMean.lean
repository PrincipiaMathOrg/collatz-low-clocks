import Mathlib

/- Finite-core slack means (lean-f prep,
   do-not-submit until FiniteCoreSlackAffine lands).
   Consumer: Ellison finite core / slack finite checks:
   two-window means stay between endpoint bounds and
   split additively. Abstract rational algebra only;
   no external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackMean

/-- An average of values under a bound is under it. -/
theorem avg_le_of_le (a b u : ℚ) (ha : a ≤ u)
    (hb : b ≤ u) : (a + b) / 2 ≤ u := by linarith

/-- An average of values above a bound is above it. -/
theorem le_avg_of_le (a b u : ℚ) (ha : u ≤ a)
    (hb : u ≤ b) : u ≤ (a + b) / 2 := by linarith

/-- Averages add componentwise. -/
theorem avg_add (a b c d : ℚ) :
    (a + b) / 2 + (c + d) / 2 =
      ((a + c) + (b + d)) / 2 := by ring

/-- Averaging a value with itself returns it. -/
theorem avg_self (a : ℚ) : (a + a) / 2 = a := by ring

/-- Deviation of the average from the right endpoint. -/
theorem avg_sub_right (a b : ℚ) :
    (a + b) / 2 - b = (a - b) / 2 := by ring

/-- Averaging is monotone in the left value. -/
theorem avg_mono_left (a b c : ℚ) (h : a ≤ b) :
    (a + c) / 2 ≤ (b + c) / 2 := by linarith

/-- The average lies between the two values. -/
theorem avg_between (a b : ℚ) (h : a ≤ b) :
    a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
  constructor <;> linarith

end Collatz.Community.Ledger.FiniteCoreSlackMean
