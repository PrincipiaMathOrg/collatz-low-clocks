import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineMidpoint
import Collatz.Community.Ledger.ShieldAffineVariance
import Collatz.Community.Ledger.ShieldAffineSecondMoment

/- Shield affine Chebyshev companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): a finite Chebyshev
   count bound for Shield affine window deviations from the
   midpoint, in exact rational form with no probability.
   Abstract rational algebra only; word realization, tree
   enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineChebyshev

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldAffineVariance
open Collatz.Community.Ledger.ShieldAffineSecondMoment

/-- Chebyshev count bound: bad indices times threshold squared
    is at most the window sum of squared deviations. -/
theorem card_bad_mul_sq_le_sum_sq_deviation (f c t : ℚ) (lo m : ℕ) :
    (((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card : ℚ)
        * t ^ 2
      ≤ ∑ k ∈ Finset.range (m + 1),
          (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by
  set bad := (Finset.range (m + 1)).filter (fun k =>
    t ^ 2 ≤ (affine f c (lo + k)
      - ShieldAffineMidpoint.midpoint f c lo m) ^ 2) with hbad
  have h1 : (bad.card : ℚ) * t ^ 2 = ∑ _k ∈ bad, t ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : (∑ _k ∈ bad, t ^ 2)
      ≤ ∑ k ∈ bad, (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by
    apply Finset.sum_le_sum
    intro k hk
    exact (Finset.mem_filter.mp hk).2
  have h3 : (∑ k ∈ bad, (affine f c (lo + k)
        - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
      ≤ ∑ k ∈ Finset.range (m + 1),
          (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _)
    intro k _ _
    exact sq_nonneg _
  rw [h1]
  exact le_trans h2 h3

/-- Chebyshev count bound with the closed second moment. -/
theorem card_bad_mul_sq_le_closed (f c t : ℚ) (lo m : ℕ) :
    (((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card : ℚ)
        * t ^ 2
      ≤ c ^ 2 * ((m : ℚ) * (m + 1) * (m + 2) / 12) := by
  have h := card_bad_mul_sq_le_sum_sq_deviation f c t lo m
  rw [sum_sq_deviation_eq_closed] at h
  exact h

/-- Divided Chebyshev bound, nonzero threshold. -/
theorem card_bad_le_closed_div_sq (f c t : ℚ) (lo m : ℕ)
    (ht : t ≠ 0) :
    (((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card : ℚ)
      ≤ c ^ 2 * ((m : ℚ) * (m + 1) * (m + 2) / 12) / t ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_ne_zero ht)]
  exact card_bad_mul_sq_le_closed f c t lo m

/-- Above the maximal squared deviation there are no bad indices. -/
theorem card_bad_eq_zero_of_sq_gt (f c t : ℚ) (lo m : ℕ)
    (ht : c ^ 2 * ((m : ℚ) / 2) ^ 2 < t ^ 2) :
    ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  ext k
  simp only [Finset.mem_filter, Finset.mem_range,
    Finset.notMem_empty, iff_false]
  intro hk
  have hkm : k ≤ m := Nat.lt_succ_iff.mp hk.1
  have hle := sq_deviation_le f c lo m k hkm
  linarith [hk.2, hle, ht]

end Collatz.Community.Ledger.ShieldAffineChebyshev
