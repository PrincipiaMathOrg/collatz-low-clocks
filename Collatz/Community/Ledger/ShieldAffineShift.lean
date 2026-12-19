import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineDomination

/- Shield affine shift companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): restarting a finite
   parameter window at an offset k is exactly replacing each
   intercept f by f + c * k, slopes unchanged; comparisons,
   merges and window properties transport verbatim.
   Abstract rational algebra only; word realization, tree
   enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineShift

open Collatz.Community.Ledger.ShieldIntercept

/-- Shifting the parameter by `k` shifts the intercept. -/
theorem affine_shift (f c : ℚ) (k a : ℕ) :
    affine f c (k + a) = affine (f + c * k) c a := by
  unfold affine
  push_cast
  ring

/-- Shifting by zero changes nothing. -/
theorem affine_shift_zero (f c : ℚ) (a : ℕ) :
    affine (f + c * (0 : ℕ)) c a = affine f c a := by
  unfold affine
  push_cast
  ring

/-- Successive shifts compose additively in the offset. -/
theorem affine_shift_add (f c : ℚ) (k l a : ℕ) :
    affine (f + c * k + c * l) c a = affine (f + c * (k + l)) c a := by
  unfold affine
  push_cast
  ring

/-- The difference of two classes is shift-invariant in form. -/
theorem diff_shift (f g c d : ℚ) (k a : ℕ) :
    affine f c (k + a) - affine g d (k + a)
      = affine (f + c * k) c a - affine (g + d * k) d a := by
  rw [affine_shift, affine_shift]

/-- Strict comparison transports across a shift. -/
theorem lt_shift_iff {f g c d : ℚ} {k a : ℕ} :
    affine f c (k + a) < affine g d (k + a)
      ↔ affine (f + c * k) c a < affine (g + d * k) d a := by
  rw [affine_shift, affine_shift]

/-- Weak comparison transports across a shift. -/
theorem le_shift_iff {f g c d : ℚ} {k a : ℕ} :
    affine f c (k + a) ≤ affine g d (k + a)
      ↔ affine (f + c * k) c a ≤ affine (g + d * k) d a := by
  rw [affine_shift, affine_shift]

/-- A merge at a shifted parameter is a merge of shifted classes. -/
theorem eq_shift_iff {f g c d : ℚ} {k a : ℕ} :
    affine f c (k + a) = affine g d (k + a)
      ↔ affine (f + c * k) c a = affine (g + d * k) d a := by
  rw [affine_shift, affine_shift]

/-- A merge somewhere in the tail is a merge of shifted classes. -/
theorem exists_eq_tail_iff {f g c d : ℚ} {k : ℕ} :
    (∃ a : ℕ, affine f c (k + a) = affine g d (k + a))
      ↔ ∃ a : ℕ, affine (f + c * k) c a = affine (g + d * k) d a := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, eq_shift_iff.mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, eq_shift_iff.mpr ha⟩

/-- Any pointwise window property transports across a shift. -/
theorem window_shift_iff {f c : ℚ} {k n : ℕ} {P : ℚ → Prop} :
    (∀ a : ℕ, a ≤ n → P (affine f c (k + a)))
      ↔ ∀ a : ℕ, a ≤ n → P (affine (f + c * k) c a) := by
  constructor
  · intro h a ha
    rw [← affine_shift]
    exact h a ha
  · intro h a ha
    rw [affine_shift]
    exact h a ha

end Collatz.Community.Ledger.ShieldAffineShift
