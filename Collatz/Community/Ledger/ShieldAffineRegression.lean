import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineMidpoint
import Collatz.Community.Ledger.ShieldAffineVariance
import Collatz.Community.Ledger.ShieldAffineCovariance

/- Shield affine regression companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): on a common window the
   regression of one Shield affine class on another is exact --
   cross-deviation, second moments and slopes satisfy the
   cross-multiplied slope-ratio identities with zero residual.
   Abstract rational algebra only; word realization, tree
   enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineRegression

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldAffineVariance
open Collatz.Community.Ledger.ShieldAffineCovariance

/-- Cross-multiplied regression identity, left slope. -/
theorem cross_mul_slope_left (f c g d : ℚ) (lo m : ℕ) :
    c * (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m)
        * (affine g d (lo + k)
          - ShieldAffineMidpoint.midpoint g d lo m))
      = d * (∑ k ∈ Finset.range (m + 1),
          (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2) := by
  rw [sum_cross_deviation_eq_closed, sum_sq_deviation_eq_closed]
  ring

/-- Cross-multiplied regression identity, right slope. -/
theorem cross_mul_slope_right (f c g d : ℚ) (lo m : ℕ) :
    d * (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m)
        * (affine g d (lo + k)
          - ShieldAffineMidpoint.midpoint g d lo m))
      = c * (∑ k ∈ Finset.range (m + 1),
          (affine g d (lo + k)
            - ShieldAffineMidpoint.midpoint g d lo m) ^ 2) := by
  rw [sum_cross_deviation_eq_closed, sum_sq_deviation_eq_closed]
  ring

/-- Second moments are in squared-slope ratio, cross-multiplied. -/
theorem second_moments_ratio_cross (f c g d : ℚ) (lo m : ℕ) :
    d ^ 2 * (∑ k ∈ Finset.range (m + 1),
        (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
      = c ^ 2 * (∑ k ∈ Finset.range (m + 1),
          (affine g d (lo + k)
            - ShieldAffineMidpoint.midpoint g d lo m) ^ 2) := by
  rw [sum_sq_deviation_eq_closed, sum_sq_deviation_eq_closed]
  ring

/-- Regression slope recovery: cross-deviation over the left
    second moment is exactly the slope ratio. -/
theorem cross_div_second_eq_slope_ratio (f c g d : ℚ) (lo m : ℕ)
    (hm : m ≠ 0) (hc : c ≠ 0) :
    (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m)
        * (affine g d (lo + k)
          - ShieldAffineMidpoint.midpoint g d lo m))
      / (∑ k ∈ Finset.range (m + 1),
          (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
      = d / c := by
  rw [sum_cross_deviation_eq_closed, sum_sq_deviation_eq_closed]
  have hm' : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hK : (m * (m + 1) * (m + 2) / 12 : ℚ) ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hm')
      (by positivity)) (by positivity)
  have hSS : c ^ 2 * (m * (m + 1) * (m + 2) / 12 : ℚ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hc) hK
  rw [div_eq_div_iff hSS hc]
  ring

/-- Slope ratio times left second moment recovers the
    cross-deviation exactly (zero regression residual, scaled). -/
theorem slope_ratio_mul_second_eq_cross (f c g d : ℚ) (lo m : ℕ)
    (hc : c ≠ 0) :
    (d / c) * (∑ k ∈ Finset.range (m + 1),
        (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
      = (∑ k ∈ Finset.range (m + 1),
          (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m)
            * (affine g d (lo + k)
              - ShieldAffineMidpoint.midpoint g d lo m)) := by
  rw [sum_sq_deviation_eq_closed, sum_cross_deviation_eq_closed,
    div_mul_eq_mul_div, div_eq_iff hc]
  ring

/-- Zero residual, cross-multiplied: the right second moment is
    fully explained by the regression on the left class. -/
theorem residual_eq_zero_cross (f c g d : ℚ) (lo m : ℕ) :
    c ^ 2 * (∑ k ∈ Finset.range (m + 1),
        (affine g d (lo + k)
          - ShieldAffineMidpoint.midpoint g d lo m) ^ 2)
      = d * c * (∑ k ∈ Finset.range (m + 1),
          (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m)
            * (affine g d (lo + k)
              - ShieldAffineMidpoint.midpoint g d lo m)) := by
  rw [sum_sq_deviation_eq_closed, sum_cross_deviation_eq_closed]
  ring

/-- Absolute cross-deviation in closed form. -/
theorem abs_cross_eq (f c g d : ℚ) (lo m : ℕ) :
    |(∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m)
        * (affine g d (lo + k)
          - ShieldAffineMidpoint.midpoint g d lo m))|
      = |c * d| * ((m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) / 12) := by
  rw [sum_cross_deviation_eq_closed, abs_mul,
    abs_of_nonneg (by positivity :
      (0 : ℚ) ≤ (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) / 12)]

end Collatz.Community.Ledger.ShieldAffineRegression
