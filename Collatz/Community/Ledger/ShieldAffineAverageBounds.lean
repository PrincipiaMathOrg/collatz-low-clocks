import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineFiniteSum

/- Shield affine average-bounds companion (lean-f, do-not-submit prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): a finite window
   average lies between the endpoint values, so endpoint sign
   checks bound the window sum. Abstract rational algebra
   only; word realization, tree enumeration and absorption
   NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineAverageBounds

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldAffineFiniteSum

/-- Window average lies between the endpoint values. -/
theorem average_between_endpoints (f c : ℚ) (lo : ℕ) :
    ∀ m : ℕ,
      min (affine f c lo) (affine f c (lo + m))
        ≤ (∑ k ∈ Finset.range (m + 1), affine f c (lo + k)) / (((m + 1 : ℕ) : ℚ))
      ∧ (∑ k ∈ Finset.range (m + 1), affine f c (lo + k)) / (((m + 1 : ℕ) : ℚ))
        ≤ max (affine f c lo) (affine f c (lo + m)) := by
  intro m
  rw [average_affine_range f c lo (m + 1) (by omega)]
  have hcast : (((m + 1 : ℕ) : ℚ) - 1) / 2 = (m : ℚ) / 2 := by
    push_cast
    ring
  rw [hcast]
  unfold affine
  push_cast
  rcases le_total 0 c with hc | hc
  · have h1 : c * (lo : ℚ) ≤ c * ((lo : ℚ) + m / 2) := by
      apply mul_le_mul_of_nonneg_left _ hc
      have : (0 : ℚ) ≤ m := by exact_mod_cast Nat.zero_le m
      linarith
    have h2 : c * ((lo : ℚ) + m / 2) ≤ c * ((lo : ℚ) + m) := by
      apply mul_le_mul_of_nonneg_left _ hc
      have : (0 : ℚ) ≤ m := by exact_mod_cast Nat.zero_le m
      linarith
    constructor
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (by linarith) (le_max_right _ _)
  · have h1 : c * ((lo : ℚ) + m) ≤ c * ((lo : ℚ) + m / 2) := by
      apply mul_le_mul_of_nonpos_left _ hc
      have : (0 : ℚ) ≤ m := by exact_mod_cast Nat.zero_le m
      linarith
    have h2 : c * ((lo : ℚ) + m / 2) ≤ c * (lo : ℚ) := by
      apply mul_le_mul_of_nonpos_left _ hc
      have : (0 : ℚ) ≤ m := by exact_mod_cast Nat.zero_le m
      linarith
    constructor
    · exact le_trans (min_le_right _ _) (by linarith)
    · exact le_trans (by linarith) (le_max_left _ _)

/-- Window sum is bounded by count times the endpoint extrema. -/
theorem sum_between_endpoints (f c : ℚ) (lo m : ℕ) :
    (((m + 1 : ℕ) : ℚ)) * min (affine f c lo) (affine f c (lo + m))
      ≤ ∑ k ∈ Finset.range (m + 1), affine f c (lo + k)
    ∧ (∑ k ∈ Finset.range (m + 1), affine f c (lo + k))
      ≤ (((m + 1 : ℕ) : ℚ)) * max (affine f c lo) (affine f c (lo + m)) := by
  have h := average_between_endpoints f c lo m
  have hpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.succ_pos m
  have hne : (((m + 1 : ℕ) : ℚ)) ≠ 0 := ne_of_gt hpos
  have hcancel : (((m + 1 : ℕ) : ℚ))
        * ((∑ k ∈ Finset.range (m + 1), affine f c (lo + k))
          / ((m + 1 : ℕ) : ℚ))
      = ∑ k ∈ Finset.range (m + 1), affine f c (lo + k) := by
    field_simp
  constructor
  · have hle := mul_le_mul_of_nonneg_left h.1 (le_of_lt hpos)
    rwa [hcancel] at hle
  · have hle := mul_le_mul_of_nonneg_left h.2 (le_of_lt hpos)
    rwa [hcancel] at hle

/-- Nonnegative endpoints give a nonnegative window sum. -/
theorem sum_nonneg_of_endpoints_nonneg {f c : ℚ} {lo m : ℕ}
    (hlo : 0 ≤ affine f c lo) (hhi : 0 ≤ affine f c (lo + m)) :
    0 ≤ ∑ k ∈ Finset.range (m + 1), affine f c (lo + k) := by
  have h := (sum_between_endpoints f c lo m).1
  have hmin : 0 ≤ min (affine f c lo) (affine f c (lo + m)) :=
    le_min hlo hhi
  have hpos : (0 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.zero_le (m + 1)
  exact le_trans (mul_nonneg hpos hmin) h

/-- Nonpositive endpoints give a nonpositive window sum. -/
theorem sum_nonpos_of_endpoints_nonpos {f c : ℚ} {lo m : ℕ}
    (hlo : affine f c lo ≤ 0) (hhi : affine f c (lo + m) ≤ 0) :
    (∑ k ∈ Finset.range (m + 1), affine f c (lo + k)) ≤ 0 := by
  have h := (sum_between_endpoints f c lo m).2
  have hmax : max (affine f c lo) (affine f c (lo + m)) ≤ 0 :=
    max_le hlo hhi
  have hpos : (0 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.zero_le (m + 1)
  exact le_trans h (mul_nonpos_of_nonneg_of_nonpos hpos hmax)

/-- Positive endpoints give a positive window average. -/
theorem average_pos_of_endpoints_pos {f c : ℚ} {lo m : ℕ}
    (hlo : 0 < affine f c lo) (hhi : 0 < affine f c (lo + m)) :
    0 < (∑ k ∈ Finset.range (m + 1), affine f c (lo + k)) / (((m + 1 : ℕ) : ℚ)) := by
  have h := (average_between_endpoints f c lo m).1
  exact lt_of_lt_of_le (lt_min hlo hhi) h

/-- Negative endpoints give a negative window average. -/
theorem average_neg_of_endpoints_neg {f c : ℚ} {lo m : ℕ}
    (hlo : affine f c lo < 0) (hhi : affine f c (lo + m) < 0) :
    (∑ k ∈ Finset.range (m + 1), affine f c (lo + k)) / (((m + 1 : ℕ) : ℚ)) < 0 := by
  have h := (average_between_endpoints f c lo m).2
  exact lt_of_le_of_lt h (max_lt hlo hhi)

end Collatz.Community.Ledger.ShieldAffineAverageBounds
