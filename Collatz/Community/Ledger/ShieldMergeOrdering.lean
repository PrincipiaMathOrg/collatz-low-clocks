import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineIdentifiability

/- Shield merge ordering companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): two affine classes
   with distinct coefficients cross at most once, and their
   order flips across a merge point.  Abstract rational algebra
   only: word realization, tree enumeration and any absorption
   probability are NOT formalized here. -/

namespace Collatz.Community.Ledger.ShieldMergeOrdering

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldAffineIdentifiability

/-- Difference of two affine states. -/
theorem affine_sub (f g c d : ℚ) (a : ℕ) :
    affine f c a - affine g d a = (f - g) + (c - d) * a := by
  unfold affine
  ring

/-- At parameter zero the affine state is the intercept. -/
theorem affine_zero (f c : ℚ) : affine f c 0 = f := by
  unfold affine
  simp

/-- Equal intercepts and smaller coefficient give a smaller
state at every positive parameter. -/
theorem affine_lt_of_intercept_eq {f g c d : ℚ} {a : ℕ}
    (hf : f = g) (hcd : c < d) (ha : 0 < a) :
    affine f c a < affine g d a := by
  unfold affine
  rw [hf]
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hmul : c * a < d * a := mul_lt_mul_of_pos_right hcd ha'
  linarith

/-- Distinct coefficients cross at most once: agreement at `a`
excludes agreement at any other parameter. -/
theorem affine_ne_of_ne_coeff {f g c d : ℚ} {a b : ℕ}
    (hcd : c ≠ d) (hab : b ≠ a)
    (h1 : affine f c a = affine g d a) :
    affine f c b ≠ affine g d b := by
  intro h2
  exact hcd (coeff_eq_of_affine_eq_two hab h2 h1)

/-- Across a merge point the difference factors through the
coefficient gap and the parameter gap. -/
theorem affine_sub_eq_mul_of_merge {f g c d : ℚ} {a a0 : ℕ}
    (h0 : affine f c a0 = affine g d a0) :
    affine f c a - affine g d a = (c - d) * ((a : ℚ) - a0) := by
  unfold affine at h0 ⊢
  linear_combination h0

/-- Order before a merge point: smaller coefficient means the
state is larger before the crossing. -/
theorem affine_gt_before_merge {f g c d : ℚ} {a a0 : ℕ}
    (h0 : affine f c a0 = affine g d a0) (hcd : c < d)
    (ha : a < a0) : affine g d a < affine f c a := by
  have hdiff := affine_sub_eq_mul_of_merge (a := a) h0
  have h1 : c - d < 0 := sub_neg.mpr hcd
  have h2 : (a : ℚ) - a0 < 0 := by
    have hcast : (a : ℚ) < a0 := by exact_mod_cast ha
    linarith
  have hpos : 0 < (c - d) * ((a : ℚ) - a0) :=
    mul_pos_of_neg_of_neg h1 h2
  linarith

/-- Order after a merge point: smaller coefficient means the
state is smaller after the crossing. -/
theorem affine_lt_after_merge {f g c d : ℚ} {a a0 : ℕ}
    (h0 : affine f c a0 = affine g d a0) (hcd : c < d)
    (ha : a0 < a) : affine f c a < affine g d a := by
  have hdiff := affine_sub_eq_mul_of_merge (a := a) h0
  have h1 : c - d < 0 := sub_neg.mpr hcd
  have h2 : (0 : ℚ) < (a : ℚ) - a0 := by
    have hcast : (a0 : ℚ) < a := by exact_mod_cast ha
    linarith
  have hneg : (c - d) * ((a : ℚ) - a0) < 0 :=
    mul_neg_of_neg_of_pos h1 h2
  linarith

/-- Slope is strictly increasing in the odd part at fixed
odd-count and clock offset. -/
theorem slope_lt_of_odd_part_lt {ok os op L : ℕ} (h : ok < os) :
    (9 : ℚ) * ok * 3 ^ op / 2 ^ L
      < 9 * os * 3 ^ op / 2 ^ L := by
  have hcast : (ok : ℚ) < os := by exact_mod_cast h
  have hpos : (0 : ℚ) < 9 * 3 ^ op := by positivity
  have hnum : (9 : ℚ) * ok * 3 ^ op < 9 * os * 3 ^ op := by
    have hmul := mul_lt_mul_of_pos_right hcast hpos
    linarith [hmul]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hnum (inv_pos.mpr (pow_pos (by norm_num) L))

end Collatz.Community.Ledger.ShieldMergeOrdering
