import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineMidpoint

/- Shield affine second-moment companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): squared deviations from
   the window midpoint factor through the slope, deviations sum to
   zero, and the parallel-axis identity holds on the window.
   Abstract rational algebra only; word realization, tree
   enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineSecondMoment

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldAffineMidpoint

/-- Squared deviation from the midpoint factors through slope. -/
theorem sq_deviation_eq (f c : ℚ) (lo m k : ℕ) :
    (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2
      = c ^ 2 * ((k : ℚ) - m / 2) ^ 2 := by
  rw [deviation_eq_slope_mul_centred]
  ring

/-- Symmetric pairs have equal squared deviation. -/
theorem sq_deviation_pair_eq (f c : ℚ) (lo m k : ℕ) (hk : k ≤ m) :
    (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2
      = (affine f c (lo + (m - k)) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by
  rw [deviation_pair_antisymm f c lo m k hk]
  ring

/-- Deviations from the midpoint sum to zero over the window. -/
theorem sum_deviation_eq_zero (f c : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m)) = 0 := by
  rw [Finset.sum_sub_distrib, sum_eq_count_mul_midpoint,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Window sum of squared deviations factors through slope. -/
theorem sum_sq_deviation_eq (f c : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
      = c ^ 2 * (∑ k ∈ Finset.range (m + 1),
          ((k : ℚ) - m / 2) ^ 2) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => sq_deviation_eq f c lo m k

/-- Parallel-axis identity on the window. -/
theorem sum_sq_eq_sum_sq_deviation_add (f c : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (affine f c (lo + k)) ^ 2)
      = (∑ k ∈ Finset.range (m + 1),
          (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
        + ((m + 1 : ℕ) : ℚ) * (ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by
  have hsum := sum_eq_count_mul_midpoint f c lo m
  have hexp : ∀ k : ℕ, (affine f c (lo + k)) ^ 2
      = (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2
        + 2 * ShieldAffineMidpoint.midpoint f c lo m * affine f c (lo + k)
        - (ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := fun k => by ring
  rw [Finset.sum_congr rfl (fun k _ => hexp k),
    Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  push_cast
  ring

/-- Each squared deviation is at most slope squared times the
    squared half-window. -/
theorem sq_deviation_le (f c : ℚ) (lo m k : ℕ) (hk : k ≤ m) :
    (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2
      ≤ c ^ 2 * ((m : ℚ) / 2) ^ 2 := by
  rw [sq_deviation_eq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
  have hk' : (k : ℚ) ≤ m := by exact_mod_cast hk
  have hm : (0 : ℚ) ≤ m := by exact_mod_cast Nat.zero_le m
  have hk0 : (0 : ℚ) ≤ k := by exact_mod_cast Nat.zero_le k
  nlinarith [sq_nonneg ((k : ℚ) - m / 2), mul_nonneg hm hk0]

/-- Zero total squared deviation on a positive window forces
    slope zero. -/
theorem slope_eq_zero_of_sum_sq_deviation_eq_zero
    (f c : ℚ) (lo m : ℕ) (hm : m ≠ 0)
    (h : (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2) = 0) :
    c = 0 := by
  have h0 := sq_deviation_eq f c lo m 0
  have hle : (affine f c (lo + 0) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2
      ≤ (∑ k ∈ Finset.range (m + 1),
          (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2) := by
    apply Finset.single_le_sum
      (f := fun k => (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
    · intro k _
      exact sq_nonneg _
    · simp
  rw [h] at hle
  have heq : (affine f c (lo + 0) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 = 0 :=
    le_antisymm hle (sq_nonneg _)
  rw [h0] at heq
  simp only [Nat.cast_zero, zero_sub] at heq
  have hm' : ((m : ℚ) / 2) ^ 2 ≠ 0 := by
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    exact pow_ne_zero 2 (div_ne_zero hmq two_ne_zero)
  have hneg : (-((m : ℚ) / 2)) ^ 2 ≠ 0 := by
    rw [neg_sq]
    exact hm'
  have hc2 : c ^ 2 = 0 := (mul_eq_zero.mp heq).resolve_right hneg
  exact sq_eq_zero_iff.mp hc2

end Collatz.Community.Ledger.ShieldAffineSecondMoment
