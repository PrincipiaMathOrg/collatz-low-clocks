import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineExtremum

/- Shield affine finite-sum companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): the exact sum and
   average of an affine class over a finite parameter window,
   so window-average sign/threshold checks reduce to the
   midpoint value. Abstract rational algebra only; word
   realization, tree enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineFiniteSum

open Collatz.Community.Ledger.ShieldIntercept

/-- Doubled window sum, division-free form. -/
theorem two_mul_sum_affine_range (f c : ℚ) (lo n : ℕ) :
    2 * (∑ k ∈ Finset.range n, affine f c (lo + k))
      = 2 * n * f + c * (2 * n * lo + n * ((n : ℚ) - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := ih
    have hkey : 2 * ((n + 1 : ℕ) : ℚ) * f
          + c * (2 * ((n + 1 : ℕ) : ℚ) * lo
            + ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1))
        = (2 * n * f + c * (2 * n * lo + n * ((n : ℚ) - 1)))
          + 2 * affine f c (lo + n) := by
      unfold affine
      push_cast
      ring
    rw [hkey]
    linarith [h]

/-- Window sum in average (midpoint) form. -/
theorem sum_affine_range (f c : ℚ) (lo n : ℕ) :
    (∑ k ∈ Finset.range n, affine f c (lo + k))
      = n * (f + c * (lo + ((n : ℚ) - 1) / 2)) := by
  have h := two_mul_sum_affine_range f c lo n
  have hkey : 2 * ((n : ℚ) * (f + c * (lo + ((n : ℚ) - 1) / 2)))
      = 2 * n * f + c * (2 * n * lo + n * ((n : ℚ) - 1)) := by
    push_cast
    ring
  linarith [h, hkey]

/-- Window average is the midpoint value, for a nonempty window. -/
theorem average_affine_range (f c : ℚ) (lo n : ℕ) (hn : n ≠ 0) :
    (∑ k ∈ Finset.range n, affine f c (lo + k)) / n
      = f + c * (lo + ((n : ℚ) - 1) / 2) := by
  rw [sum_affine_range]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- Sum from the origin. -/
theorem sum_affine_range_zero (f c : ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n, affine f c k)
      = n * (f + c * (((n : ℚ) - 1) / 2)) := by
  have h := sum_affine_range f c 0 n
  simpa using h

/-- Zero slope: the window sum is the count times the intercept. -/
theorem sum_affine_range_slope_zero (f : ℚ) (lo n : ℕ) :
    (∑ k ∈ Finset.range n, affine f 0 (lo + k)) = n * f := by
  rw [sum_affine_range]
  simp

/-- Difference of two classes sums as the difference class. -/
theorem sum_diff_affine_range (f g c d : ℚ) (lo n : ℕ) :
    (∑ k ∈ Finset.range n, (affine f c (lo + k) - affine g d (lo + k)))
      = n * ((f - g) + (c - d) * (lo + ((n : ℚ) - 1) / 2)) := by
  have hpoint : ∀ k : ℕ, affine f c (lo + k) - affine g d (lo + k)
      = affine (f - g) (c - d) (lo + k) := by
    intro k
    unfold affine
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun k _ => hpoint k)]
  exact sum_affine_range (f - g) (c - d) lo n

/-- Singleton window. -/
theorem sum_affine_range_one (f c : ℚ) (lo : ℕ) :
    (∑ k ∈ Finset.range 1, affine f c (lo + k)) = affine f c lo := by
  simp

/-- Two-point window sum is the endpoint sum. -/
theorem sum_affine_range_two (f c : ℚ) (lo : ℕ) :
    (∑ k ∈ Finset.range 2, affine f c (lo + k))
      = affine f c lo + affine f c (lo + 1) := by
  simp [Finset.sum_range_succ]

end Collatz.Community.Ledger.ShieldAffineFiniteSum
