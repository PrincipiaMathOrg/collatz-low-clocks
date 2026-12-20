import Mathlib

/- Finite-core slack convex combinations (lean-f prep,
   Disjoint landed d59be994).
   Consumer: Ellison finite core / slack finite checks:
   convex combinations of window totals and averages stay
   between the two values. Abstract rational algebra only;
   no external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackConvex

/-- A convex combination lies below the larger endpoint
    bound: if both values are at most `u`, so is the mix. -/
theorem convex_le_of_le (a b u w : ℚ) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (ha : a ≤ u) (hb : b ≤ u) :
    w * a + (1 - w) * b ≤ u := by
  have h1 : w * a ≤ w * u :=
    mul_le_mul_of_nonneg_left ha hw0
  have h2 : (1 - w) * b ≤ (1 - w) * u :=
    mul_le_mul_of_nonneg_left hb (by linarith)
  linarith

/-- A convex combination lies above the smaller endpoint
    bound: if both values are at least `u`, so is the mix. -/
theorem le_convex_of_le (a b u w : ℚ) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (ha : u ≤ a) (hb : u ≤ b) :
    u ≤ w * a + (1 - w) * b := by
  have h1 : w * u ≤ w * a :=
    mul_le_mul_of_nonneg_left ha hw0
  have h2 : (1 - w) * u ≤ (1 - w) * b :=
    mul_le_mul_of_nonneg_left hb (by linarith)
  linarith

/-- The mix is at most the maximum of the endpoints. -/
theorem convex_le_max (a b w : ℚ) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) :
    w * a + (1 - w) * b ≤ max a b :=
  convex_le_of_le a b (max a b) w hw0 hw1
    (le_max_left a b) (le_max_right a b)

/-- The mix is at least the minimum of the endpoints. -/
theorem min_le_convex (a b w : ℚ) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) :
    min a b ≤ w * a + (1 - w) * b :=
  le_convex_of_le a b (min a b) w hw0 hw1
    (min_le_left a b) (min_le_right a b)

/-- Mixing equal values returns the value. -/
theorem convex_self (a w : ℚ) :
    w * a + (1 - w) * a = a := by ring

/-- The midpoint is the half-weight mix. -/
theorem midpoint_eq_convex (a b : ℚ) :
    (a + b) / 2 = (1 / 2) * a + (1 - 1 / 2) * b := by
  ring

/-- Deviation of the mix from `b` is the weighted gap. -/
theorem convex_sub_right (a b w : ℚ) :
    w * a + (1 - w) * b - b = w * (a - b) := by ring

end Collatz.Community.Ledger.FiniteCoreSlackConvex
