import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldMergeOrdering
import Collatz.Community.Ledger.ShieldAffineCrossing

/- Shield affine threshold companion (lean-f, do-not-submit prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): the merge parameter of
   two affine classes is the explicit rational threshold
   (g-f)/(c-d), and the sign of the difference on either side is
   decided by comparing the class parameter with that threshold.
   This makes the finite merge check a single rational comparison.
   Abstract rational algebra only. -/

namespace Collatz.Community.Ledger.ShieldAffineThreshold

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldMergeOrdering
open Collatz.Community.Ledger.ShieldAffineCrossing

/-- Merge at parameter `a` iff `a` equals the rational threshold. -/
theorem eq_iff_cross_eq {f g c d : ℚ} {a : ℕ} (hcd : c ≠ d) :
    affine f c a = affine g d a ↔ (a : ℚ) = (g - f) / (c - d) := by
  have hne : c - d ≠ 0 := sub_ne_zero.mpr hcd
  unfold affine
  rw [eq_div_iff hne]
  constructor <;> intro h <;> linarith

/-- No merge anywhere when the threshold is not a natural cast. -/
theorem affine_ne_of_threshold_not_nat {f g c d : ℚ} (hcd : c ≠ d)
    (h : ∀ a : ℕ, (a : ℚ) ≠ (g - f) / (c - d)) (a : ℕ) :
    affine f c a ≠ affine g d a := by
  intro heq
  exact h a ((eq_iff_cross_eq hcd).mp heq)

/-- Winning slope: difference positive iff past the threshold. -/
theorem diff_pos_iff_of_lt {f g c d : ℚ} {a : ℕ} (h : d < c) :
    0 < affine f c a - affine g d a ↔ (g - f) / (c - d) < a := by
  rw [div_lt_iff₀ (sub_pos.mpr h)]
  unfold affine
  constructor <;> intro hh <;> linarith

/-- Winning slope: difference negative iff before the threshold. -/
theorem diff_neg_iff_of_lt {f g c d : ℚ} {a : ℕ} (h : d < c) :
    affine f c a - affine g d a < 0 ↔ (a : ℚ) < (g - f) / (c - d) := by
  rw [lt_div_iff₀ (sub_pos.mpr h)]
  unfold affine
  constructor <;> intro hh <;> linarith

/-- Losing slope: difference positive iff before the threshold,
written with the positive denominator `d - c`. -/
theorem diff_pos_iff_of_gt {f g c d : ℚ} {a : ℕ} (h : c < d) :
    0 < affine f c a - affine g d a ↔ (a : ℚ) < (f - g) / (d - c) := by
  rw [lt_div_iff₀ (sub_pos.mpr h)]
  unfold affine
  constructor <;> intro hh <;> linarith

/-- Losing slope: difference negative iff past the threshold,
written with the positive denominator `d - c`. -/
theorem diff_neg_iff_of_gt {f g c d : ℚ} {a : ℕ} (h : c < d) :
    affine f c a - affine g d a < 0 ↔ (f - g) / (d - c) < a := by
  rw [div_lt_iff₀ (sub_pos.mpr h)]
  unfold affine
  constructor <;> intro hh <;> linarith

/-- Window form: winning slope and threshold below the window
force a positive difference throughout the window. -/
theorem diff_pos_on_window_of_threshold_lt {f g c d : ℚ}
    {lo a : ℕ} (h : d < c) (hlo : lo ≤ a)
    (ht : (g - f) / (c - d) < lo) :
    0 < affine f c a - affine g d a := by
  rw [diff_pos_iff_of_lt h]
  have hcast : (lo : ℚ) ≤ a := by exact_mod_cast hlo
  linarith

end Collatz.Community.Ledger.ShieldAffineThreshold
