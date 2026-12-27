import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineMidpoint

/- Shield affine Jensen/secant companion (lean-f, do-not-submit prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): every secant of a Shield
   affine class has the same slope, weighted Jensen holds with
   equality, and any three window points are collinear. Abstract
   rational algebra only; word realization, tree enumeration and
   absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineJensen

open Collatz.Community.Ledger.ShieldIntercept

/-- Every secant slope equals the class slope. -/
theorem secant_slope_eq (f c : ℚ) (x y : ℕ) (h : x ≠ y) :
    (affine f c y - affine f c x) / ((y : ℚ) - x) = c := by
  have h' : ((y : ℚ) - x) ≠ 0 := by
    intro hz
    apply h
    have : (y : ℚ) = x := by linarith
    exact_mod_cast this.symm
  rw [div_eq_iff h']
  unfold affine
  push_cast
  ring

/-- Any two secant slopes are equal. -/
theorem secant_slope_const (f c : ℚ) (x y u v : ℕ)
    (hxy : x ≠ y) (huv : u ≠ v) :
    (affine f c y - affine f c x) / ((y : ℚ) - x)
      = (affine f c v - affine f c u) / ((v : ℚ) - u) := by
  rw [secant_slope_eq f c x y hxy, secant_slope_eq f c u v huv]

/-- Weighted Jensen holds with equality for affine classes. -/
theorem weighted_jensen_eq (f c t : ℚ) (x y : ℕ) :
    (1 - t) * affine f c x + t * affine f c y
      = f + c * ((1 - t) * x + t * y) := by
  unfold affine
  push_cast
  ring

/-- Jensen inequality direction: convex bound is attained. -/
theorem weighted_jensen_le (f c t : ℚ) (x y : ℕ) :
    f + c * ((1 - t) * x + t * y)
      ≤ (1 - t) * affine f c x + t * affine f c y :=
  le_of_eq (weighted_jensen_eq f c t x y).symm

/-- Jensen inequality direction: concave bound is attained. -/
theorem weighted_jensen_ge (f c t : ℚ) (x y : ℕ) :
    (1 - t) * affine f c x + t * affine f c y
      ≤ f + c * ((1 - t) * x + t * y) :=
  le_of_eq (weighted_jensen_eq f c t x y)

/-- Three window points are collinear (cross-multiplied form). -/
theorem three_point_collinear (f c : ℚ) (x y z : ℕ) :
    (affine f c y - affine f c x) * ((z : ℚ) - x)
      = (affine f c z - affine f c x) * ((y : ℚ) - x) := by
  unfold affine
  push_cast
  ring

/-- Midpoint Jensen: endpoint average is the centre value. -/
theorem midpoint_jensen_eq (f c : ℚ) (lo m : ℕ) :
    (affine f c lo + affine f c (lo + m)) / 2
      = ShieldAffineMidpoint.midpoint f c lo m := by
  unfold affine ShieldAffineMidpoint.midpoint
  push_cast
  ring

/-- Secant numerator factors through slope and index gap. -/
theorem secant_numerator_eq (f c : ℚ) (x y : ℕ) :
    affine f c y - affine f c x = c * ((y : ℚ) - x) := by
  unfold affine
  push_cast
  ring

end Collatz.Community.Ledger.ShieldAffineJensen
