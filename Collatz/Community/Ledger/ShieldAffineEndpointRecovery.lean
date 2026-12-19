import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineMidpoint

/- Shield affine endpoint-recovery companion (lean-f, do-not-submit prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): slope and intercept are
   recovered from window endpoints, values are endpoint
   interpolations, and equal endpoints on a positive window force
   slope zero. Abstract rational algebra only; word realization,
   tree enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineEndpointRecovery

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldAffineMidpoint

/-- Endpoint difference is slope times window length. -/
theorem endpoint_diff (f c : ℚ) (lo m : ℕ) :
    affine f c (lo + m) - affine f c lo = c * m := by
  unfold affine
  push_cast
  ring

/-- Slope recovered from endpoints on a positive window. -/
theorem slope_eq_endpoint_diff_div (f c : ℚ) (lo m : ℕ) (hm : m ≠ 0) :
    c = (affine f c (lo + m) - affine f c lo) / m := by
  rw [endpoint_diff]
  field_simp

/-- Intercept recovered from the left endpoint and slope. -/
theorem intercept_eq_left_sub_slope_mul (f c : ℚ) (lo : ℕ) :
    f = affine f c lo - c * lo := by
  unfold affine
  ring

/-- Value as endpoint interpolation on a positive window. -/
theorem affine_eq_interpolation (f c : ℚ) (lo m k : ℕ) (hm : m ≠ 0) :
    affine f c (lo + k)
      = (1 - k / (m : ℚ)) * affine f c lo
        + (k / (m : ℚ)) * affine f c (lo + m) := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  unfold affine
  field_simp
  push_cast
  ring

/-- Equal endpoints on a positive window force slope zero. -/
theorem slope_eq_zero_of_endpoints_eq (f c : ℚ) (lo m : ℕ)
    (hm : m ≠ 0) (h : affine f c (lo + m) = affine f c lo) :
    c = 0 := by
  have hd := endpoint_diff f c lo m
  rw [h] at hd
  simp at hd
  rcases hd with hc | hm'
  · exact hc
  · exact absurd (by exact_mod_cast hm' : m = 0) hm

/-- Slope zero makes every window value equal the intercept. -/
theorem affine_eq_intercept_of_slope_zero (f : ℚ) (a : ℕ) :
    affine f 0 a = f := by
  unfold affine
  ring

/-- Equal endpoints make the whole window constant at intercept. -/
theorem affine_eq_intercept_of_endpoints_eq (f c : ℚ) (lo m k : ℕ)
    (hm : m ≠ 0) (h : affine f c (lo + m) = affine f c lo) :
    affine f c (lo + k) = f := by
  rw [slope_eq_zero_of_endpoints_eq f c lo m hm h]
  exact affine_eq_intercept_of_slope_zero f (lo + k)

/-- Midpoint value as endpoint interpolation at half length. -/
theorem midpoint_eq_interpolation_half (f c : ℚ) (lo m : ℕ) :
    ShieldAffineMidpoint.midpoint f c lo m
      = affine f c lo + (affine f c (lo + m) - affine f c lo) / 2 := by
  unfold ShieldAffineMidpoint.midpoint affine
  push_cast
  ring

end Collatz.Community.Ledger.ShieldAffineEndpointRecovery
