import Mathlib

/- Finite-core slack affine maps (lean-f prep,
   do-not-submit until FiniteCoreSlackSign lands).
   Consumer: Ellison finite core / slack finite checks:
   affine rescaling of window totals. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackAffine

/-- Affine map of a sum splits. -/
theorem affine_add (a b x y : ℚ) :
    a * (x + y) + b = (a * x + b) + a * y := by ring

/-- Affine map of a difference splits. -/
theorem affine_sub (a b x y : ℚ) :
    a * (x - y) + b = (a * x + b) - a * y := by ring

/-- Composition of affine maps is affine. -/
theorem affine_comp (a b c x : ℚ) :
    a * (c * x + b) = (a * c) * x + a * b := by ring

/-- Nonnegative slope preserves order. -/
theorem affine_mono_of_nonneg (a b x y : ℚ)
    (ha : 0 ≤ a) (h : x ≤ y) :
    a * x + b ≤ a * y + b := by
  have h1 : a * x ≤ a * y :=
    mul_le_mul_of_nonneg_left h ha
  linarith

/-- Nonpositive slope reverses order. -/
theorem affine_anti_of_nonpos (a b x y : ℚ)
    (ha : a ≤ 0) (h : x ≤ y) :
    a * y + b ≤ a * x + b := by
  have h1 : a * y ≤ a * x :=
    mul_le_mul_of_nonpos_left h ha
  linarith

/-- Removing the offset recovers the scaled total. -/
theorem affine_sub_offset (a b x : ℚ) :
    (a * x + b) - b = a * x := by ring

/-- Unit slope is a pure shift. -/
theorem affine_one (b x : ℚ) :
    1 * x + b = x + b := by ring

end Collatz.Community.Ledger.FiniteCoreSlackAffine
