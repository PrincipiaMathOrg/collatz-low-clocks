import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineFiniteSum

/- Shield affine pairing companion (lean-f, do-not-submit prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): symmetric pairs in a
   finite window have constant sum, and the window average is
   the endpoint average. Abstract rational algebra only; word
   realization, tree enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffinePairing

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldAffineFiniteSum

/-- Symmetric pair sum is constant across the window. -/
theorem affine_pair_sum (f c : ℚ) (lo m k : ℕ) (hk : k ≤ m) :
    affine f c (lo + k) + affine f c (lo + (m - k))
      = 2 * f + c * (2 * lo + m) := by
  unfold affine
  have hcast : ((lo + (m - k) : ℕ) : ℚ) = lo + m - k := by
    have h1 : lo + (m - k) = lo + m - k := by omega
    rw [h1, Nat.cast_sub (by omega : k ≤ lo + m)]
    push_cast
    ring
  rw [hcast]
  push_cast
  ring

/-- Pair sum equals the endpoint sum. -/
theorem affine_pair_sum_eq_endpoints (f c : ℚ) (lo m k : ℕ) (hk : k ≤ m) :
    affine f c (lo + k) + affine f c (lo + (m - k))
      = affine f c lo + affine f c (lo + m) := by
  rw [affine_pair_sum f c lo m k hk]
  unfold affine
  push_cast
  ring

/-- Window average is the endpoint average. -/
theorem average_eq_endpoint_average (f c : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), affine f c (lo + k)) / (((m + 1 : ℕ) : ℚ))
      = (affine f c lo + affine f c (lo + m)) / 2 := by
  rw [average_affine_range f c lo (m + 1) (by omega)]
  unfold affine
  push_cast
  ring

/-- Window sum is count times the endpoint average. -/
theorem sum_eq_count_mul_endpoint_average (f c : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), affine f c (lo + k))
      = ((m + 1 : ℕ) : ℚ) * ((affine f c lo + affine f c (lo + m)) / 2) := by
  have h := average_eq_endpoint_average f c lo m
  have hne : (((m + 1 : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero m
  have hcancel : (((m + 1 : ℕ) : ℚ))
        * ((∑ k ∈ Finset.range (m + 1), affine f c (lo + k))
          / ((m + 1 : ℕ) : ℚ))
      = ∑ k ∈ Finset.range (m + 1), affine f c (lo + k) := by
    field_simp
  rw [← hcancel, h]

/-- Difference-class symmetric pair sum is constant. -/
theorem diff_pair_sum (f g c d : ℚ) (lo m k : ℕ) (hk : k ≤ m) :
    (affine f c (lo + k) - affine g d (lo + k))
      + (affine f c (lo + (m - k)) - affine g d (lo + (m - k)))
    = 2 * (f - g) + (c - d) * (2 * lo + m) := by
  have h1 := affine_pair_sum f c lo m k hk
  have h2 := affine_pair_sum g d lo m k hk
  have hkey : 2 * (f - g) + (c - d) * (2 * (lo : ℚ) + m)
      = (2 * f + c * (2 * lo + m)) - (2 * g + d * (2 * lo + m)) := by
    ring
  rw [hkey]
  linarith [h1, h2]

end Collatz.Community.Ledger.ShieldAffinePairing
