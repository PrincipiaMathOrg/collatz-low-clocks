import Mathlib

/- Finite-core slack caps (lean-f prep,
   Residual landed 51064fd2).
   Consumer: Ellison finite core / slack finite checks:
   capping a block total at a budget, cap monotonicity,
   and capped-sum bounds. Abstract rational algebra
   only; no external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackCap

/-- A capped total never exceeds the cap. -/
theorem min_le_cap (a x : ℚ) : min a x ≤ x := min_le_right a x

/-- A capped total never exceeds the original. -/
theorem min_le_self (a x : ℚ) : min a x ≤ a := min_le_left a x

/-- Capping is monotone in the total. -/
theorem min_mono (a b x : ℚ) (h : a ≤ b) :
    min a x ≤ min b x := by
  rcases le_total a x with h1 | h1 <;> rcases le_total b x with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; exact h
  · rw [min_eq_left h1, min_eq_right h2]; exact h1
  · rw [min_eq_right h1, min_eq_left h2]; linarith
  · exact (min_eq_right h1).le.trans (min_eq_right h2).ge

/-- Capping is monotone in the cap. -/
theorem min_mono_cap (a x y : ℚ) (h : x ≤ y) :
    min a x ≤ min a y := by
  rcases le_total a x with h1 | h1 <;> rcases le_total a y with h2 | h2
  · exact (min_eq_left h1).le.trans (min_eq_left h2).ge
  · rw [min_eq_left h1, min_eq_right h2]; linarith
  · rw [min_eq_right h1, min_eq_left h2]; exact h1
  · rw [min_eq_right h1, min_eq_right h2]; exact h

/-- Below the cap, capping changes nothing. -/
theorem min_eq_self_of_le (a x : ℚ) (h : a ≤ x) :
    min a x = a := min_eq_left h

/-- Above the cap, capping gives the cap. -/
theorem min_eq_cap_of_le (a x : ℚ) (h : x ≤ a) :
    min a x = x := min_eq_right h

/-- Capped blocks sum under the combined cap. -/
theorem min_add_min_le (a b x y : ℚ) :
    min a x + min b y ≤ x + y := by
  have h1 := min_le_right a x
  have h2 := min_le_right b y
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackCap
