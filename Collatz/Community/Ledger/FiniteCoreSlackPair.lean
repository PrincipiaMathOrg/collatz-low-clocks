import Mathlib

/- Finite-core slack pair bounds (lean-f prep,
   do-not-submit until FiniteCoreSlackSpread lands).
   Consumer: Ellison finite core / slack finite checks:
   two window totals combine through max/min exactly.
   Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackPair

/-- Left total is at most the pair maximum. -/
theorem le_max_left_pair (a b : ℚ) : a ≤ max a b :=
  le_max_left a b

/-- Right total is at most the pair maximum. -/
theorem le_max_right_pair (a b : ℚ) : b ≤ max a b :=
  le_max_right a b

/-- Pair minimum is at most the left total. -/
theorem min_le_left_pair (a b : ℚ) : min a b ≤ a :=
  min_le_left a b

/-- Pair minimum is at most the right total. -/
theorem min_le_right_pair (a b : ℚ) : min a b ≤ b :=
  min_le_right a b

/-- Pair maximum fits a budget both totals fit. -/
theorem max_le_of_le_pair (a b c : ℚ)
    (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c :=
  max_le ha hb

/-- A floor both totals clear is at most the pair minimum. -/
theorem le_min_of_le_pair (a b c : ℚ)
    (ha : c ≤ a) (hb : c ≤ b) : c ≤ min a b :=
  le_min ha hb

/-- Pair maximum plus pair minimum is the pair sum. -/
theorem max_add_min_pair (a b : ℚ) :
    max a b + min a b = a + b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]

end Collatz.Community.Ledger.FiniteCoreSlackPair
