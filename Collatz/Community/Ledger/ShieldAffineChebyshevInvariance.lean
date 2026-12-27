import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineMidpoint
import Collatz.Community.Ledger.ShieldAffineTranslationScaling

/- Shield affine Chebyshev invariance companion (lean-f prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff:
   the Chebyshev bad-index count is invariant under window
   translation and intercept shift, and under nonzero scaling
   with the threshold scaled by the same factor. Abstract
   rational algebra only; word realization, tree enumeration
   and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineChebyshevInvariance

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldAffineTranslationScaling

/-- Bad-index count is invariant under window translation. -/
theorem card_bad_shift_lo (f c t : ℚ) (lo m s : ℕ) :
    ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + s + k)
          - ShieldAffineMidpoint.midpoint f c (lo + s) m) ^ 2)).card
      = ((Finset.range (m + 1)).filter (fun k =>
          t ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card := by
  congr 1
  apply Finset.filter_congr
  intro k _
  rw [deviation_shift_lo]

/-- Bad-index count is invariant under intercept shift. -/
theorem card_bad_intercept_shift (f c t u : ℚ) (lo m : ℕ) :
    ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine (f + u) c (lo + k)
          - ShieldAffineMidpoint.midpoint (f + u) c lo m) ^ 2)).card
      = ((Finset.range (m + 1)).filter (fun k =>
          t ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card := by
  congr 1
  apply Finset.filter_congr
  intro k _
  rw [deviation_intercept_shift]

/-- Bad-index count is invariant under nonzero scaling with
    the threshold scaled by the same factor. -/
theorem card_bad_scale (f c t r : ℚ) (lo m : ℕ) (hr : r ≠ 0) :
    ((Finset.range (m + 1)).filter (fun k =>
        (r * t) ^ 2 ≤ (affine (r * f) (r * c) (lo + k)
          - ShieldAffineMidpoint.midpoint (r * f) (r * c) lo m) ^ 2)).card
      = ((Finset.range (m + 1)).filter (fun k =>
          t ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card := by
  congr 1
  apply Finset.filter_congr
  intro k _
  rw [deviation_scale]
  have hr2 : (0 : ℚ) < r ^ 2 := sq_pos_of_ne_zero hr
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ hr2
    have h' : r ^ 2 * t ^ 2
        ≤ r ^ 2 * (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by
      have e1 : (r * t) ^ 2 = r ^ 2 * t ^ 2 := by ring
      have e2 : (r * (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m)) ^ 2
          = r ^ 2 * (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by ring
      rw [e1, e2] at h
      exact h
    exact h'
  · intro h
    have h' := mul_le_mul_of_nonneg_left h (le_of_lt hr2)
    have e1 : (r * t) ^ 2 = r ^ 2 * t ^ 2 := by ring
    have e2 : (r * (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m)) ^ 2
        = r ^ 2 * (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by ring
    rw [e1, e2]
    exact h'

/-- Bad-index count is invariant under negation. -/
theorem card_bad_neg (f c t : ℚ) (lo m : ℕ) :
    ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine (-f) (-c) (lo + k)
          - ShieldAffineMidpoint.midpoint (-f) (-c) lo m) ^ 2)).card
      = ((Finset.range (m + 1)).filter (fun k =>
          t ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card := by
  congr 1
  apply Finset.filter_congr
  intro k _
  rw [deviation_neg, neg_sq]

end Collatz.Community.Ledger.ShieldAffineChebyshevInvariance
