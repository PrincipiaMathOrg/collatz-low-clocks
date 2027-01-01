import Mathlib

/- Finite-core slack clamps (lean-f prep,
   do-not-submit until FiniteCoreSlackFloor lands).
   Consumer: Ellison finite core / slack finite checks:
   clamping a block total between floor and cap.
   Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackClamp

/-- A clamped total is at most the cap, when floor
    does not exceed cap. -/
theorem clamp_le_cap (a x y : ℚ) (h : x ≤ y) :
    min (max a x) y ≤ y := min_le_right _ _

/-- A clamped total is at least the floor, when floor
    does not exceed cap. -/
theorem floor_le_clamp (a x y : ℚ) (h : x ≤ y) :
    x ≤ min (max a x) y := by
  exact le_min (le_max_right a x) h

/-- Inside the band, clamping changes nothing. -/
theorem clamp_eq_self (a x y : ℚ)
    (hx : x ≤ a) (hy : a ≤ y) :
    min (max a x) y = a := by
  rw [max_eq_left hx, min_eq_left hy]

/-- Below the floor, clamping gives the floor. -/
theorem clamp_eq_floor (a x y : ℚ)
    (ha : a ≤ x) (h : x ≤ y) :
    min (max a x) y = x := by
  rw [max_eq_right ha, min_eq_left h]

/-- Above the cap, clamping gives the cap. -/
theorem clamp_eq_cap (a x y : ℚ)
    (hx : x ≤ y) (hy : y ≤ a) :
    min (max a x) y = y := by
  rw [min_eq_right]
  exact le_trans hy (le_max_left a x)

/-- Clamping is monotone in the total. -/
theorem clamp_mono (a b x y : ℚ) (h : a ≤ b) :
    min (max a x) y ≤ min (max b x) y := by
  exact min_le_min (max_le_max h le_rfl) le_rfl

/-- Clamped blocks sum under the combined cap. -/
theorem clamp_add_clamp_le (a b x y u v : ℚ) :
    min (max a x) y + min (max b u) v ≤ y + v := by
  have h1 := min_le_right (max a x) y
  have h2 := min_le_right (max b u) v
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackClamp
