import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldMergeOrdering
import Collatz.Community.Ledger.ShieldAffineFiniteWindow

/- Shield affine Lipschitz / sharp-slack companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): the endpoint slack
   certificate of ShieldAffineFiniteWindow is sharp, and the
   difference of two affine classes varies across a finite
   window by exactly the coefficient gap times the width.
   Abstract rational algebra only. -/

namespace Collatz.Community.Ledger.ShieldAffineLipschitz

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldMergeOrdering
open Collatz.Community.Ledger.ShieldAffineFiniteWindow

/-- Exact variation of the difference across a window. -/
theorem diff_sub_eq (f g c d : ℚ) (a b : ℕ) :
    (affine f c b - affine g d b) - (affine f c a - affine g d a)
      = (c - d) * ((b : ℚ) - a) := by
  rw [affine_sub, affine_sub]
  ring

/-- Absolute variation is exactly the coefficient gap times
the parameter distance. -/
theorem abs_diff_sub_eq {f g c d : ℚ} {a b : ℕ} (hab : a ≤ b) :
    |(affine f c b - affine g d b) - (affine f c a - affine g d a)|
      = |c - d| * ((b : ℚ) - a) := by
  rw [diff_sub_eq, abs_mul]
  have hcast : (0 : ℚ) ≤ (b : ℚ) - a := by
    have h : (a : ℚ) ≤ b := by exact_mod_cast hab
    linarith
  rw [abs_of_nonneg hcast]

/-- Lipschitz bound across a finite window of given width. -/
theorem abs_diff_sub_le_of_width {f g c d : ℚ} {lo a hi : ℕ}
    (hlo : lo ≤ a) (hhi : a ≤ hi) :
    |(affine f c a - affine g d a) - (affine f c lo - affine g d lo)|
      ≤ |c - d| * ((hi : ℚ) - lo) := by
  rw [abs_diff_sub_eq hlo]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h1 : (a : ℚ) ≤ hi := by exact_mod_cast hhi
  linarith

/-- One affine state is Lipschitz with constant `|c|`. -/
theorem abs_affine_sub_eq {f c : ℚ} {a b : ℕ} (hab : a ≤ b) :
    |affine f c b - affine f c a| = |c| * ((b : ℚ) - a) := by
  unfold affine
  have h : f + c * b - (f + c * a) = c * ((b : ℚ) - a) := by ring
  rw [h, abs_mul]
  have hcast : (0 : ℚ) ≤ (b : ℚ) - a := by
    have h2 : (a : ℚ) ≤ b := by exact_mod_cast hab
    linarith
  rw [abs_of_nonneg hcast]

/-- Sharpness of the endpoint slack certificate: the smaller
endpoint difference is attained, so no larger uniform lower
bound holds on the whole window. -/
theorem endpoint_slack_sharp (f g c d : ℚ) {lo hi : ℕ} (hle : lo ≤ hi) :
    (affine f c lo - affine g d lo
        ≤ affine f c hi - affine g d hi
      ∧ ∀ s : ℚ, (∀ a : ℕ, lo ≤ a → a ≤ hi →
          s ≤ affine f c a - affine g d a) →
        s ≤ affine f c lo - affine g d lo)
    ∨ (affine f c hi - affine g d hi
        ≤ affine f c lo - affine g d lo
      ∧ ∀ s : ℚ, (∀ a : ℕ, lo ≤ a → a ≤ hi →
          s ≤ affine f c a - affine g d a) →
        s ≤ affine f c hi - affine g d hi) := by
  rcases le_total (affine f c lo - affine g d lo)
      (affine f c hi - affine g d hi) with h | h
  · left
    exact ⟨h, fun s hs => hs lo le_rfl hle⟩
  · right
    exact ⟨h, fun s hs => hs hi hle le_rfl⟩

end Collatz.Community.Ledger.ShieldAffineLipschitz
