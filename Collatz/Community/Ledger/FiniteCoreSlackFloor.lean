import Mathlib

/- Finite-core slack floors (lean-f prep,
   do-not-submit until FiniteCoreSlackCap lands).
   Consumer: Ellison finite core / slack finite checks:
   flooring a block total at a lower bound, floor
   monotonicity, and floored-sum bounds. Abstract
   rational algebra only; no external constant,
   absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackFloor

/-- A floored total is at least the floor. -/
theorem le_max_floor (a x : ℚ) : x ≤ max a x :=
  le_max_right a x

/-- A floored total is at least the original. -/
theorem le_max_self (a x : ℚ) : a ≤ max a x :=
  le_max_left a x

/-- Flooring is monotone in the total. -/
theorem max_mono (a b x : ℚ) (h : a ≤ b) :
    max a x ≤ max b x :=
  max_le_max h le_rfl

/-- Flooring is monotone in the floor. -/
theorem max_mono_floor (a x y : ℚ) (h : x ≤ y) :
    max a x ≤ max a y :=
  max_le_max le_rfl h

/-- Above the floor, flooring changes nothing. -/
theorem max_eq_self_of_le (a x : ℚ) (h : x ≤ a) :
    max a x = a := max_eq_left h

/-- Below the floor, flooring gives the floor. -/
theorem max_eq_floor_of_le (a x : ℚ) (h : a ≤ x) :
    max a x = x := max_eq_right h

/-- Floored blocks sum above the combined floor. -/
theorem le_max_add_max (a b x y : ℚ) :
    x + y ≤ max a x + max b y := by
  have h1 := le_max_right a x
  have h2 := le_max_right b y
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackFloor
