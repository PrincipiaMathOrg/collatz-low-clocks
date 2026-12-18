import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffinePairing

/- Shield affine midpoint companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): the window midpoint
   value is the endpoint average, symmetric pairs average to it,
   deviations are antisymmetric, and the window sum/average are
   count times / equal to it. Abstract rational algebra only;
   word realization, tree enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineMidpoint

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldAffinePairing

/-- Midpoint value of the window, at the rational centre. -/
def midpoint (f c : ℚ) (lo m : ℕ) : ℚ :=
  f + c * (lo + m / 2)

/-- Endpoint sum is twice the midpoint value. -/
theorem endpoint_sum_eq_two_mul_midpoint (f c : ℚ) (lo m : ℕ) :
    affine f c lo + affine f c (lo + m) = 2 * midpoint f c lo m := by
  unfold affine midpoint
  push_cast
  ring

/-- Endpoint average is the midpoint value. -/
theorem endpoint_average_eq_midpoint (f c : ℚ) (lo m : ℕ) :
    (affine f c lo + affine f c (lo + m)) / 2 = midpoint f c lo m := by
  rw [endpoint_sum_eq_two_mul_midpoint]
  ring

/-- Symmetric pair average is the midpoint value. -/
theorem pair_average_eq_midpoint (f c : ℚ) (lo m k : ℕ) (hk : k ≤ m) :
    (affine f c (lo + k) + affine f c (lo + (m - k))) / 2
      = midpoint f c lo m := by
  rw [affine_pair_sum_eq_endpoints f c lo m k hk,
    endpoint_average_eq_midpoint]

/-- Deviations from the midpoint are antisymmetric under pairing. -/
theorem deviation_pair_antisymm (f c : ℚ) (lo m k : ℕ) (hk : k ≤ m) :
    affine f c (lo + k) - midpoint f c lo m
      = -(affine f c (lo + (m - k)) - midpoint f c lo m) := by
  have h := pair_average_eq_midpoint f c lo m k hk
  linarith

/-- Deviation from the midpoint is slope times centred offset. -/
theorem deviation_eq_slope_mul_centred (f c : ℚ) (lo m k : ℕ) :
    affine f c (lo + k) - midpoint f c lo m
      = c * (k - m / 2) := by
  unfold affine midpoint
  push_cast
  ring

/-- Window average is the midpoint value. -/
theorem average_eq_midpoint (f c : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), affine f c (lo + k))
        / (((m + 1 : ℕ) : ℚ))
      = midpoint f c lo m := by
  rw [average_eq_endpoint_average, endpoint_average_eq_midpoint]

/-- Window sum is count times the midpoint value. -/
theorem sum_eq_count_mul_midpoint (f c : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), affine f c (lo + k))
      = ((m + 1 : ℕ) : ℚ) * midpoint f c lo m := by
  rw [sum_eq_count_mul_endpoint_average, endpoint_average_eq_midpoint]

/-- Midpoint value lies between the endpoint values. -/
theorem midpoint_between_endpoints (f c : ℚ) (lo m : ℕ) :
    (affine f c lo ≤ midpoint f c lo m
      ∧ midpoint f c lo m ≤ affine f c (lo + m))
    ∨ (affine f c (lo + m) ≤ midpoint f c lo m
      ∧ midpoint f c lo m ≤ affine f c lo) := by
  have hm : (0 : ℚ) ≤ m := by exact_mod_cast Nat.zero_le m
  unfold affine midpoint
  push_cast
  rcases le_total 0 c with hc | hc
  · left
    constructor <;> nlinarith [mul_nonneg hc hm]
  · right
    constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hm]

end Collatz.Community.Ledger.ShieldAffineMidpoint
