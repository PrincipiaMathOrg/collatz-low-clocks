import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineShift

/- Shield affine extremum companion (lean-f, do-not-submit prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): a single affine class
   is monotone/antitone according to its slope sign, and on a
   finite window its values lie between the endpoint values, so
   window extrema are endpoint checks. Abstract rational algebra
   only; word realization, tree enumeration and absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineExtremum

open Collatz.Community.Ledger.ShieldIntercept

/-- Positive slope gives a strictly monotone class. -/
theorem strictMono_of_pos {f c : ℚ} (hc : 0 < c) :
    StrictMono (affine f c) := by
  intro a b hab
  show affine f c a < affine f c b
  unfold affine
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  have hmul : c * (a : ℚ) < c * (b : ℚ) :=
    mul_lt_mul_of_pos_left hab' hc
  linarith

/-- Negative slope gives a strictly antitone class. -/
theorem strictAnti_of_neg {f c : ℚ} (hc : c < 0) :
    StrictAnti (affine f c) := by
  intro a b hab
  show affine f c b < affine f c a
  unfold affine
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  have hmul : c * (b : ℚ) < c * (a : ℚ) :=
    mul_lt_mul_of_neg_left hab' hc
  linarith

/-- Nonnegative slope gives a monotone class. -/
theorem monotone_of_nonneg {f c : ℚ} (hc : 0 ≤ c) :
    Monotone (affine f c) := by
  intro a b hab
  show affine f c a ≤ affine f c b
  unfold affine
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hmul : c * (a : ℚ) ≤ c * (b : ℚ) :=
    mul_le_mul_of_nonneg_left hab' hc
  linarith

/-- Nonpositive slope gives an antitone class. -/
theorem antitone_of_nonpos {f c : ℚ} (hc : c ≤ 0) :
    Antitone (affine f c) := by
  intro a b hab
  show affine f c b ≤ affine f c a
  unfold affine
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hmul : c * (b : ℚ) ≤ c * (a : ℚ) :=
    mul_le_mul_of_nonpos_left hab' hc
  linarith

/-- Zero slope gives a constant class. -/
theorem affine_const_of_slope_zero {f : ℚ} (a b : ℕ) :
    affine f 0 a = affine f 0 b := by
  unfold affine
  simp

/-- On a window, values lie between the endpoint values. -/
theorem affine_between_endpoints {f c : ℚ} {lo a hi : ℕ}
    (hlo : lo ≤ a) (hhi : a ≤ hi) :
    min (affine f c lo) (affine f c hi) ≤ affine f c a
      ∧ affine f c a ≤ max (affine f c lo) (affine f c hi) := by
  rcases le_total 0 c with hc | hc
  · have h1 : affine f c lo ≤ affine f c a := monotone_of_nonneg hc hlo
    have h2 : affine f c a ≤ affine f c hi := monotone_of_nonneg hc hhi
    constructor
    · exact le_trans (min_le_left _ _) h1
    · exact le_trans h2 (le_max_right _ _)
  · have h1 : affine f c a ≤ affine f c lo := antitone_of_nonpos hc hlo
    have h2 : affine f c hi ≤ affine f c a := antitone_of_nonpos hc hhi
    constructor
    · exact le_trans (min_le_right _ _) h2
    · exact le_trans h1 (le_max_left _ _)

/-- Window maximum is attained at an endpoint. -/
theorem affine_le_endpoint_max {f c : ℚ} {lo a hi : ℕ}
    (hlo : lo ≤ a) (hhi : a ≤ hi) :
    affine f c a ≤ max (affine f c lo) (affine f c hi) :=
  (affine_between_endpoints hlo hhi).2

/-- Window minimum is attained at an endpoint. -/
theorem endpoint_min_le_affine {f c : ℚ} {lo a hi : ℕ}
    (hlo : lo ≤ a) (hhi : a ≤ hi) :
    min (affine f c lo) (affine f c hi) ≤ affine f c a :=
  (affine_between_endpoints hlo hhi).1

end Collatz.Community.Ledger.ShieldAffineExtremum
