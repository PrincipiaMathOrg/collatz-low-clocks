import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldMergeOrdering

/- Shield affine finite-window companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): on a finite parameter
   window, checking the two endpoints certifies the sign of the
   difference of two affine classes at every interior parameter,
   and a crossed pair with smaller coefficient never re-crosses.
   Abstract rational algebra only: word realization, tree
   enumeration and any absorption probability are NOT formalized
   here. -/

namespace Collatz.Community.Ledger.ShieldAffineFiniteWindow

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldMergeOrdering

/-- One step of an affine state adds exactly the coefficient. -/
theorem affine_succ_sub (f c : ℚ) (a : ℕ) :
    affine f c (a + 1) - affine f c a = c := by
  unfold affine
  push_cast
  ring

/-- Iterating `n` steps adds exactly `n` times the coefficient. -/
theorem affine_add_nat (f c : ℚ) (a n : ℕ) :
    affine f c (a + n) = affine f c a + n * c := by
  unfold affine
  push_cast
  ring

/-- One step of the difference of two affine states adds exactly
the coefficient gap. -/
theorem diff_succ (f g c d : ℚ) (a : ℕ) :
    (affine f c (a + 1) - affine g d (a + 1))
      = (affine f c a - affine g d a) + (c - d) := by
  unfold affine
  push_cast
  ring

/-- With `c ≤ d` the difference is antitone in the parameter. -/
theorem diff_antitone_of_coeff_le {f g c d : ℚ} {a b : ℕ}
    (hcd : c ≤ d) (hab : a ≤ b) :
    affine f c b - affine g d b ≤ affine f c a - affine g d a := by
  rw [affine_sub, affine_sub]
  have hcast : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hmul : (c - d) * b ≤ (c - d) * a :=
    mul_le_mul_of_nonpos_left hcast (sub_nonpos.mpr hcd)
  linarith

/-- With `d ≤ c` the difference is monotone in the parameter. -/
theorem diff_mono_of_coeff_le {f g c d : ℚ} {a b : ℕ}
    (hdc : d ≤ c) (hab : a ≤ b) :
    affine f c a - affine g d a ≤ affine f c b - affine g d b := by
  rw [affine_sub, affine_sub]
  have hcast : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hmul : (c - d) * a ≤ (c - d) * b :=
    mul_le_mul_of_nonneg_left hcast (sub_nonneg.mpr hdc)
  linarith

/-- Finite-window slack certificate: a lower bound holding at
both endpoints of a window holds at every interior parameter,
with no hypothesis on the coefficient order. -/
theorem le_diff_of_endpoints {f g c d s : ℚ} {lo a hi : ℕ}
    (hlo : lo ≤ a) (hhi : a ≤ hi)
    (h1 : s ≤ affine f c lo - affine g d lo)
    (h2 : s ≤ affine f c hi - affine g d hi) :
    s ≤ affine f c a - affine g d a := by
  rcases le_total c d with hcd | hdc
  · exact le_trans h2 (diff_antitone_of_coeff_le hcd hhi)
  · exact le_trans h1 (diff_mono_of_coeff_le hdc hlo)

/-- Finite-window upper certificate at both endpoints. -/
theorem diff_le_of_endpoints {f g c d s : ℚ} {lo a hi : ℕ}
    (hlo : lo ≤ a) (hhi : a ≤ hi)
    (h1 : affine f c lo - affine g d lo ≤ s)
    (h2 : affine f c hi - affine g d hi ≤ s) :
    affine f c a - affine g d a ≤ s := by
  rcases le_total c d with hcd | hdc
  · exact le_trans (diff_antitone_of_coeff_le hcd hlo) h1
  · exact le_trans (diff_mono_of_coeff_le hdc hhi) h2

/-- Strict order at both endpoints certifies strict order at
every interior parameter of the finite window. -/
theorem affine_lt_of_endpoints {f g c d : ℚ} {lo a hi : ℕ}
    (hlo : lo ≤ a) (hhi : a ≤ hi)
    (h1 : affine f c lo < affine g d lo)
    (h2 : affine f c hi < affine g d hi) :
    affine f c a < affine g d a := by
  rcases lt_trichotomy c d with hcd | hcd | hdc
  · rcases eq_or_lt_of_le hlo with heq | hlt
    · subst heq; exact h1
    · have hdiff : affine f c a - affine g d a
          < affine f c lo - affine g d lo := by
        rw [affine_sub, affine_sub]
        have hcast : (lo : ℚ) < a := by exact_mod_cast hlt
        have hmul : (c - d) * a < (c - d) * lo :=
          mul_lt_mul_of_neg_left hcast (sub_neg.mpr hcd)
        linarith
      have hneg : affine f c lo - affine g d lo < 0 := sub_neg.mpr h1
      linarith
  · have hdiff : affine f c a - affine g d a
        = affine f c lo - affine g d lo := by
      rw [affine_sub, affine_sub, hcd]
      ring
    have hneg : affine f c lo - affine g d lo < 0 := sub_neg.mpr h1
    linarith
  · rcases eq_or_lt_of_le hhi with heq | hlt
    · subst heq; exact h2
    · have hdiff : affine f c a - affine g d a
          < affine f c hi - affine g d hi := by
        rw [affine_sub, affine_sub]
        have hcast : (a : ℚ) < hi := by exact_mod_cast hlt
        have hmul : (c - d) * a < (c - d) * hi :=
          mul_lt_mul_of_pos_left hcast (sub_pos.mpr hdc)
        linarith
      have hneg : affine f c hi - affine g d hi < 0 := sub_neg.mpr h2
      linarith

/-- No re-crossing after a crossing: with `c ≤ d`, once the
difference is negative it stays negative at all later
parameters. -/
theorem diff_neg_of_le {f g c d : ℚ} {lo a : ℕ}
    (hcd : c ≤ d) (hlo : lo ≤ a)
    (h : affine f c lo - affine g d lo < 0) :
    affine f c a - affine g d a < 0 :=
  lt_of_le_of_lt (diff_antitone_of_coeff_le hcd hlo) h

/-- Before a crossing: with `c ≤ d`, a positive difference at
`hi` was positive at every earlier parameter. -/
theorem diff_pos_of_le {f g c d : ℚ} {a hi : ℕ}
    (hcd : c ≤ d) (hhi : a ≤ hi)
    (h : 0 < affine f c hi - affine g d hi) :
    0 < affine f c a - affine g d a :=
  lt_of_lt_of_le h (diff_antitone_of_coeff_le hcd hhi)

end Collatz.Community.Ledger.ShieldAffineFiniteWindow
