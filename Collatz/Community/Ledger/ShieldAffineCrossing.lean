import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldMergeOrdering
import Collatz.Community.Ledger.ShieldAffineFiniteWindow
import Collatz.Community.Ledger.ShieldAffineLipschitz

/- Shield affine crossing companion (lean-f, do-not-submit prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): two distinct affine
   classes cross at most once, and the difference is strictly
   monotone by coefficient order, so sign past a crossing is
   forced. Abstract rational algebra only. -/

namespace Collatz.Community.Ledger.ShieldAffineCrossing

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldMergeOrdering
open Collatz.Community.Ledger.ShieldAffineFiniteWindow
open Collatz.Community.Ledger.ShieldAffineLipschitz

/-- Equality at two distinct parameters forces identical classes. -/
theorem coeff_intercept_eq_of_eq_at_two {f g c d : ℚ} {a b : ℕ}
    (hab : a ≠ b)
    (ha : affine f c a = affine g d a)
    (hb : affine f c b = affine g d b) :
    c = d ∧ f = g := by
  unfold affine at ha hb
  have h : (c - d) * ((a : ℚ) - b) = 0 := by
    linear_combination ha - hb
  have hne : (a : ℚ) - b ≠ 0 := by
    have hcast : (a : ℚ) ≠ b := by exact_mod_cast hab
    exact sub_ne_zero.mpr hcast
  have hc : c = d := by
    rcases mul_eq_zero.mp h with h1 | h1
    · linarith
    · exact absurd h1 hne
  refine ⟨hc, ?_⟩
  rw [hc] at ha
  linarith

/-- Equality at two distinct parameters propagates everywhere. -/
theorem affine_eq_all_of_eq_at_two {f g c d : ℚ} {a b : ℕ}
    (hab : a ≠ b)
    (ha : affine f c a = affine g d a)
    (hb : affine f c b = affine g d b) (x : ℕ) :
    affine f c x = affine g d x := by
  obtain ⟨hc, hf⟩ := coeff_intercept_eq_of_eq_at_two hab ha hb
  rw [hf, hc]

/-- Distinct coefficients: equality holds at at most one parameter. -/
theorem eq_of_eq_of_coeff_ne {f g c d : ℚ} {a b : ℕ}
    (hcd : c ≠ d)
    (ha : affine f c a = affine g d a)
    (hb : affine f c b = affine g d b) :
    a = b := by
  by_contra hab
  exact hcd (coeff_intercept_eq_of_eq_at_two hab ha hb).1

/-- Difference is strictly monotone when the first slope wins. -/
theorem strictMono_diff_of_lt {f g c d : ℚ} (h : d < c) :
    StrictMono fun a : ℕ => affine f c a - affine g d a := by
  intro a b hab
  show affine f c a - affine g d a < affine f c b - affine g d b
  rw [affine_sub, affine_sub]
  have hcast : (a : ℚ) < b := by exact_mod_cast hab
  have hmul := mul_lt_mul_of_pos_left hcast (sub_pos.mpr h)
  linarith

/-- Difference is strictly antitone when the second slope wins. -/
theorem strictAnti_diff_of_lt {f g c d : ℚ} (h : c < d) :
    StrictAnti fun a : ℕ => affine f c a - affine g d a := by
  intro a b hab
  show affine f c b - affine g d b < affine f c a - affine g d a
  rw [affine_sub, affine_sub]
  have hcast : (a : ℚ) < b := by exact_mod_cast hab
  have hmul := mul_lt_mul_of_pos_left hcast (sub_pos.mpr h)
  linarith

/-- Past a crossing with winning slope, the difference is positive. -/
theorem diff_pos_of_eq_zero_of_lt {f g c d : ℚ} {a b : ℕ}
    (h : d < c) (hab : a < b)
    (ha : affine f c a - affine g d a = 0) :
    0 < affine f c b - affine g d b := by
  have hlt := strictMono_diff_of_lt (f := f) (g := g) h hab
  simp only [] at hlt
  rw [ha] at hlt
  exact hlt

/-- Past a crossing with losing slope, the difference is negative. -/
theorem diff_neg_of_eq_zero_of_lt {f g c d : ℚ} {a b : ℕ}
    (h : c < d) (hab : a < b)
    (ha : affine f c a - affine g d a = 0) :
    affine f c b - affine g d b < 0 := by
  have hlt := strictAnti_diff_of_lt (f := f) (g := g) h hab
  simp only [] at hlt
  rw [ha] at hlt
  exact hlt

end Collatz.Community.Ledger.ShieldAffineCrossing
