import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineSeparation

/- Shield affine domination companion (lean-f, do-not-submit prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): one affine class is
   dominated by another at every class parameter iff both its
   intercept and its slope are dominated; strict domination at
   every parameter iff strict intercept and dominated slope.
   Global pruning is therefore two rational comparisons.
   Abstract rational algebra only; word realization, tree
   enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineDomination

open Collatz.Community.Ledger.ShieldIntercept

/-- Dominated intercept and slope give domination everywhere. -/
theorem le_all_of_le_le {f g c d : ℚ} (hf : f ≤ g) (hc : c ≤ d)
    (a : ℕ) : affine f c a ≤ affine g d a := by
  unfold affine
  have ha : (0 : ℚ) ≤ a := by positivity
  have hmul : c * (a : ℚ) ≤ d * (a : ℚ) :=
    mul_le_mul_of_nonneg_right hc ha
  linarith

/-- Domination everywhere forces intercept and slope domination. -/
theorem le_le_of_le_all {f g c d : ℚ}
    (h : ∀ a : ℕ, affine f c a ≤ affine g d a) :
    f ≤ g ∧ c ≤ d := by
  constructor
  · have h0 := h 0
    unfold affine at h0
    simpa using h0
  · by_contra hlt
    push_neg at hlt
    obtain ⟨a, ha⟩ := exists_nat_gt ((g - f) / (c - d))
    have hpos : (0 : ℚ) < c - d := sub_pos.mpr hlt
    have hmul : g - f < (c - d) * a := by
      rw [div_lt_iff₀ hpos] at ha
      linarith
    have ha' := h a
    unfold affine at ha'
    linarith

/-- Global domination is exactly intercept plus slope domination. -/
theorem le_all_iff {f g c d : ℚ} :
    (∀ a : ℕ, affine f c a ≤ affine g d a) ↔ f ≤ g ∧ c ≤ d :=
  ⟨le_le_of_le_all, fun h a => le_all_of_le_le h.1 h.2 a⟩

/-- Strict intercept and dominated slope give strict domination
everywhere. -/
theorem lt_all_of_lt_le {f g c d : ℚ} (hf : f < g) (hc : c ≤ d)
    (a : ℕ) : affine f c a < affine g d a := by
  unfold affine
  have ha : (0 : ℚ) ≤ a := by positivity
  have hmul : c * (a : ℚ) ≤ d * (a : ℚ) :=
    mul_le_mul_of_nonneg_right hc ha
  linarith

/-- Strict domination everywhere forces strict intercept and
dominated slope. -/
theorem lt_le_of_lt_all {f g c d : ℚ}
    (h : ∀ a : ℕ, affine f c a < affine g d a) :
    f < g ∧ c ≤ d := by
  constructor
  · have h0 := h 0
    unfold affine at h0
    simpa using h0
  · exact (le_le_of_le_all fun a => le_of_lt (h a)).2

/-- Strict global domination is exactly strict intercept plus
slope domination. -/
theorem lt_all_iff {f g c d : ℚ} :
    (∀ a : ℕ, affine f c a < affine g d a) ↔ f < g ∧ c ≤ d :=
  ⟨lt_le_of_lt_all, fun h a => lt_all_of_lt_le h.1 h.2 a⟩

/-- Equal slopes: domination everywhere is intercept comparison. -/
theorem le_all_iff_of_slope_eq {f g c : ℚ} :
    (∀ a : ℕ, affine f c a ≤ affine g c a) ↔ f ≤ g := by
  rw [le_all_iff]
  exact and_iff_left le_rfl

end Collatz.Community.Ledger.ShieldAffineDomination
