import Mathlib
import Collatz.Community.Ledger.ShieldIntercept

/- Shield affine extrema companion (lean-f, do-not-submit prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): on a finite window an
   affine class is trapped between its endpoint values, is
   monotone or antitone according to the slope sign, and has
   exact oscillation and Lipschitz constants. Abstract rational
   algebra only; word realization, tree enumeration and
   absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineExtrema

open Collatz.Community.Ledger.ShieldIntercept

/-- Nonnegative slope: the class is monotone in the index. -/
theorem monotone_of_slope_nonneg (f c : ℚ) (hc : 0 ≤ c)
    (x y : ℕ) (h : x ≤ y) :
    affine f c x ≤ affine f c y := by
  unfold affine
  have hxy : (x : ℚ) ≤ y := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_left hxy hc
  linarith

/-- Nonpositive slope: the class is antitone in the index. -/
theorem antitone_of_slope_nonpos (f c : ℚ) (hc : c ≤ 0)
    (x y : ℕ) (h : x ≤ y) :
    affine f c y ≤ affine f c x := by
  unfold affine
  have hxy : (x : ℚ) ≤ y := by exact_mod_cast h
  have := mul_le_mul_of_nonpos_left hxy hc
  linarith

/-- Window trap: every window value lies between the two
    endpoint values, whichever slope sign holds. -/
theorem window_between_endpoints (f c : ℚ) (lo m k : ℕ)
    (hlo : lo ≤ k) (hhi : k ≤ lo + m) :
    min (affine f c lo) (affine f c (lo + m)) ≤ affine f c k
      ∧ affine f c k
        ≤ max (affine f c lo) (affine f c (lo + m)) := by
  rcases le_total 0 c with hc | hc
  · constructor
    · exact le_trans (min_le_left _ _)
        (monotone_of_slope_nonneg f c hc lo k hlo)
    · exact le_trans (monotone_of_slope_nonneg f c hc k (lo + m) hhi)
        (le_max_right _ _)
  · constructor
    · exact le_trans (min_le_right _ _)
        (antitone_of_slope_nonpos f c hc k (lo + m) hhi)
    · exact le_trans (antitone_of_slope_nonpos f c hc lo k hlo)
        (le_max_left _ _)

/-- Exact endpoint oscillation on a window of length m. -/
theorem endpoint_oscillation (f c : ℚ) (lo m : ℕ) :
    |affine f c (lo + m) - affine f c lo| = |c| * m := by
  unfold affine
  have h : f + c * ((lo + m : ℕ) : ℚ) - (f + c * lo) = c * m := by
    push_cast
    ring
  rw [h, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ m)]

/-- Exact Lipschitz identity between any two indices. -/
theorem abs_sub_eq (f c : ℚ) (x y : ℕ) :
    |affine f c y - affine f c x| = |c| * |(y : ℚ) - x| := by
  unfold affine
  have h : f + c * (y : ℚ) - (f + c * x) = c * ((y : ℚ) - x) := by ring
  rw [h, abs_mul]

/-- Window oscillation bound: two window values differ by at
    most the endpoint oscillation. -/
theorem window_abs_sub_le (f c : ℚ) (lo m x y : ℕ)
    (hxlo : lo ≤ x) (hxhi : x ≤ lo + m)
    (hylo : lo ≤ y) (hyhi : y ≤ lo + m) :
    |affine f c y - affine f c x| ≤ |c| * m := by
  rw [abs_sub_eq]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  have hx : (lo : ℚ) ≤ x := by exact_mod_cast hxlo
  have hx' : (x : ℚ) ≤ lo + m := by
    have := hxhi
    exact_mod_cast this
  have hy : (lo : ℚ) ≤ y := by exact_mod_cast hylo
  have hy' : (y : ℚ) ≤ lo + m := by
    have := hyhi
    exact_mod_cast this
  rw [abs_le]
  constructor <;> linarith

end Collatz.Community.Ledger.ShieldAffineExtrema
