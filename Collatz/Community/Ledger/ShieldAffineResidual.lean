import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineMidpoint

/- Shield affine residual companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): the regression residual
   of one Shield affine class on another vanishes pointwise on a
   common window, in cross-multiplied form with no division, so
   residual sums and residual second moments are exactly zero.
   Abstract rational algebra only; word realization, tree
   enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineResidual

open Collatz.Community.Ledger.ShieldIntercept

/-- Cross-multiplied pointwise residual vanishes. -/
theorem residual_cross_eq_zero (f c g d : ℚ) (lo m k : ℕ) :
    c * (affine g d (lo + k)
        - ShieldAffineMidpoint.midpoint g d lo m)
      - d * (affine f c (lo + k)
        - ShieldAffineMidpoint.midpoint f c lo m) = 0 := by
  rw [ShieldAffineMidpoint.deviation_eq_slope_mul_centred,
    ShieldAffineMidpoint.deviation_eq_slope_mul_centred]
  ring

/-- Pointwise residual with the slope ratio, left slope nonzero. -/
theorem residual_eq_zero (f c g d : ℚ) (lo m k : ℕ) (hc : c ≠ 0) :
    (affine g d (lo + k)
        - ShieldAffineMidpoint.midpoint g d lo m)
      - (d / c) * (affine f c (lo + k)
        - ShieldAffineMidpoint.midpoint f c lo m) = 0 := by
  rw [ShieldAffineMidpoint.deviation_eq_slope_mul_centred,
    ShieldAffineMidpoint.deviation_eq_slope_mul_centred]
  field_simp
  ring

/-- Window sum of cross-multiplied residuals vanishes. -/
theorem sum_residual_cross_eq_zero (f c g d : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (c * (affine g d (lo + k)
          - ShieldAffineMidpoint.midpoint g d lo m)
        - d * (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m))) = 0 := by
  exact Finset.sum_eq_zero fun k _ =>
    residual_cross_eq_zero f c g d lo m k

/-- Window sum of squared cross-multiplied residuals vanishes. -/
theorem sum_sq_residual_cross_eq_zero (f c g d : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (c * (affine g d (lo + k)
          - ShieldAffineMidpoint.midpoint g d lo m)
        - d * (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m)) ^ 2) = 0 := by
  exact Finset.sum_eq_zero fun k _ => by
    rw [residual_cross_eq_zero f c g d lo m k]
    norm_num

/-- Right deviation is the slope ratio times the left deviation. -/
theorem deviation_eq_slope_ratio_mul (f c g d : ℚ) (lo m k : ℕ)
    (hc : c ≠ 0) :
    (affine g d (lo + k)
        - ShieldAffineMidpoint.midpoint g d lo m)
      = (d / c) * (affine f c (lo + k)
        - ShieldAffineMidpoint.midpoint f c lo m) := by
  have h := residual_eq_zero f c g d lo m k hc
  linarith

/-- Cross-multiplied deviations are proportional, no division. -/
theorem deviation_cross_eq (f c g d : ℚ) (lo m k : ℕ) :
    c * (affine g d (lo + k)
        - ShieldAffineMidpoint.midpoint g d lo m)
      = d * (affine f c (lo + k)
        - ShieldAffineMidpoint.midpoint f c lo m) := by
  have h := residual_cross_eq_zero f c g d lo m k
  linarith

end Collatz.Community.Ledger.ShieldAffineResidual
