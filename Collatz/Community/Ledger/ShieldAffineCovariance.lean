import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineMidpoint
import Collatz.Community.Ledger.ShieldAffineSecondMoment
import Collatz.Community.Ledger.ShieldAffineVariance

/- Shield affine covariance companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): cross-deviation sums of
   two Shield affine classes on a common window factor through
   the product of slopes with the exact variance constant, so
   Cauchy-Schwarz is an equality on affine windows.
   Abstract rational algebra only; word realization, tree
   enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineCovariance

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldAffineVariance

/-- Cross-deviation at one index factors through both slopes. -/
theorem cross_deviation_eq (f c g d : ℚ) (lo m k : ℕ) :
    (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m)
      * (affine g d (lo + k) - ShieldAffineMidpoint.midpoint g d lo m)
      = c * d * ((k : ℚ) - m / 2) ^ 2 := by
  rw [ShieldAffineMidpoint.deviation_eq_slope_mul_centred,
    ShieldAffineMidpoint.deviation_eq_slope_mul_centred]
  ring

/-- Window cross-deviation sum factors through slope product. -/
theorem sum_cross_deviation_eq (f c g d : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m)
        * (affine g d (lo + k)
          - ShieldAffineMidpoint.midpoint g d lo m))
      = c * d * (∑ k ∈ Finset.range (m + 1),
          ((k : ℚ) - m / 2) ^ 2) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => cross_deviation_eq f c g d lo m k

/-- Window covariance closed form. -/
theorem sum_cross_deviation_eq_closed (f c g d : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m)
        * (affine g d (lo + k)
          - ShieldAffineMidpoint.midpoint g d lo m))
      = c * d * (m * (m + 1) * (m + 2) / 12) := by
  rw [sum_cross_deviation_eq, sum_centred_sq_eq]

/-- Cauchy-Schwarz is an equality on affine windows: the squared
    cross-deviation sum equals the product of second moments. -/
theorem cross_sq_eq_mul_second_moments (f c g d : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m)
        * (affine g d (lo + k)
          - ShieldAffineMidpoint.midpoint g d lo m)) ^ 2
      = (∑ k ∈ Finset.range (m + 1),
          (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
        * (∑ k ∈ Finset.range (m + 1),
          (affine g d (lo + k)
            - ShieldAffineMidpoint.midpoint g d lo m) ^ 2) := by
  rw [sum_cross_deviation_eq_closed, sum_sq_deviation_eq_closed,
    sum_sq_deviation_eq_closed]
  ring

/-- Sign of the window covariance is the sign of the slope
    product on a positive window. -/
theorem sum_cross_deviation_nonneg_iff (f c g d : ℚ) (lo m : ℕ)
    (hm : m ≠ 0) :
    0 ≤ (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m)
        * (affine g d (lo + k)
          - ShieldAffineMidpoint.midpoint g d lo m))
      ↔ 0 ≤ c * d := by
  rw [sum_cross_deviation_eq_closed]
  have hm' : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hpos : (0 : ℚ) < m * (m + 1) * (m + 2) / 12 := by
    apply div_pos _ (by norm_num)
    exact mul_pos (mul_pos hm' (by positivity)) (by positivity)
  constructor
  · intro h
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg hpos
    linarith
  · intro h
    exact mul_nonneg h (le_of_lt hpos)

/-- Zero window covariance on a positive window forces a zero
    slope. -/
theorem slope_eq_zero_of_sum_cross_deviation_eq_zero
    (f c g d : ℚ) (lo m : ℕ) (hm : m ≠ 0)
    (h : (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m)
        * (affine g d (lo + k)
          - ShieldAffineMidpoint.midpoint g d lo m)) = 0) :
    c = 0 ∨ d = 0 := by
  rw [sum_cross_deviation_eq_closed] at h
  have hm' : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hpos : (m * (m + 1) * (m + 2) / 12 : ℚ) ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hm')
      (by positivity)) (by positivity)
  have hcd : c * d = 0 := (mul_eq_zero.mp h).resolve_right hpos
  exact mul_eq_zero.mp hcd

end Collatz.Community.Ledger.ShieldAffineCovariance
