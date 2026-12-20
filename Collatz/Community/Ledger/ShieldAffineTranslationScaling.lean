import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineMidpoint

/- Shield affine translation/scaling companion (lean-f prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): translating a Shield
   affine window or shifting its intercept leaves deviations
   and squared-deviation sums unchanged; scaling intercept and
   slope scales midpoint/deviations and the squared sum by the
   square. Abstract rational algebra only; word realization,
   tree enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineTranslationScaling

open Collatz.Community.Ledger.ShieldIntercept

/-- Translating the window start translates the midpoint. -/
theorem midpoint_shift_lo (f c : ℚ) (lo m s : ℕ) :
    ShieldAffineMidpoint.midpoint f c (lo + s) m
      = ShieldAffineMidpoint.midpoint f c lo m + c * s := by
  unfold ShieldAffineMidpoint.midpoint
  push_cast
  ring

/-- Shifting the intercept shifts the midpoint equally. -/
theorem midpoint_intercept_shift (f c t : ℚ) (lo m : ℕ) :
    ShieldAffineMidpoint.midpoint (f + t) c lo m
      = ShieldAffineMidpoint.midpoint f c lo m + t := by
  unfold ShieldAffineMidpoint.midpoint
  ring

/-- Deviations are invariant under window translation. -/
theorem deviation_shift_lo (f c : ℚ) (lo m s k : ℕ) :
    affine f c (lo + s + k)
        - ShieldAffineMidpoint.midpoint f c (lo + s) m
      = affine f c (lo + k)
        - ShieldAffineMidpoint.midpoint f c lo m := by
  rw [ShieldAffineMidpoint.deviation_eq_slope_mul_centred,
    ShieldAffineMidpoint.deviation_eq_slope_mul_centred]

/-- Deviations are invariant under intercept shift. -/
theorem deviation_intercept_shift (f c t : ℚ) (lo m k : ℕ) :
    affine (f + t) c (lo + k)
        - ShieldAffineMidpoint.midpoint (f + t) c lo m
      = affine f c (lo + k)
        - ShieldAffineMidpoint.midpoint f c lo m := by
  rw [ShieldAffineMidpoint.deviation_eq_slope_mul_centred,
    ShieldAffineMidpoint.deviation_eq_slope_mul_centred]

/-- Window translation equals an intercept shift of slope times s. -/
theorem affine_shift_lo_eq_intercept_shift (f c : ℚ) (lo s k : ℕ) :
    affine f c (lo + s + k) = affine (f + c * s) c (lo + k) := by
  unfold affine
  push_cast
  ring

/-- Squared-deviation sum is invariant under window translation. -/
theorem sum_sq_deviation_shift_lo (f c : ℚ) (lo m s : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + s + k)
        - ShieldAffineMidpoint.midpoint f c (lo + s) m) ^ 2)
      = ∑ k ∈ Finset.range (m + 1),
          (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by
  apply Finset.sum_congr rfl
  intro k _
  rw [deviation_shift_lo]

/-- Scaling intercept and slope scales the affine value. -/
theorem affine_scale (f c r : ℚ) (a : ℕ) :
    affine (r * f) (r * c) a = r * affine f c a := by
  unfold affine
  ring

/-- Scaling intercept and slope scales the midpoint. -/
theorem midpoint_scale (f c r : ℚ) (lo m : ℕ) :
    ShieldAffineMidpoint.midpoint (r * f) (r * c) lo m
      = r * ShieldAffineMidpoint.midpoint f c lo m := by
  unfold ShieldAffineMidpoint.midpoint
  ring

/-- Scaling scales every deviation by the same factor. -/
theorem deviation_scale (f c r : ℚ) (lo m k : ℕ) :
    affine (r * f) (r * c) (lo + k)
        - ShieldAffineMidpoint.midpoint (r * f) (r * c) lo m
      = r * (affine f c (lo + k)
        - ShieldAffineMidpoint.midpoint f c lo m) := by
  rw [affine_scale, midpoint_scale]
  ring

/-- Squared-deviation sum scales by the square of the factor. -/
theorem sum_sq_deviation_scale (f c r : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (affine (r * f) (r * c) (lo + k)
        - ShieldAffineMidpoint.midpoint (r * f) (r * c) lo m) ^ 2)
      = r ^ 2 * ∑ k ∈ Finset.range (m + 1),
          (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [deviation_scale]
  ring

/-- Negation flips midpoint and deviations, preserves squared sum. -/
theorem sum_sq_deviation_neg (f c : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (affine (-f) (-c) (lo + k)
        - ShieldAffineMidpoint.midpoint (-f) (-c) lo m) ^ 2)
      = ∑ k ∈ Finset.range (m + 1),
          (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by
  have h := sum_sq_deviation_scale f c (-1) lo m
  simpa using h

/-- Intercept shift leaves the squared-deviation sum unchanged. -/
theorem sum_sq_deviation_intercept_shift (f c t : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (affine (f + t) c (lo + k)
        - ShieldAffineMidpoint.midpoint (f + t) c lo m) ^ 2)
      = ∑ k ∈ Finset.range (m + 1),
          (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by
  apply Finset.sum_congr rfl
  intro k _
  rw [deviation_intercept_shift]

/-- Negation negates the midpoint. -/
theorem midpoint_neg (f c : ℚ) (lo m : ℕ) :
    ShieldAffineMidpoint.midpoint (-f) (-c) lo m
      = - ShieldAffineMidpoint.midpoint f c lo m := by
  have h := midpoint_scale f c (-1) lo m
  simpa using h

/-- Negation negates every deviation. -/
theorem deviation_neg (f c : ℚ) (lo m k : ℕ) :
    affine (-f) (-c) (lo + k)
        - ShieldAffineMidpoint.midpoint (-f) (-c) lo m
      = - (affine f c (lo + k)
        - ShieldAffineMidpoint.midpoint f c lo m) := by
  have h := deviation_scale f c (-1) lo m k
  simpa using h

end Collatz.Community.Ledger.ShieldAffineTranslationScaling
