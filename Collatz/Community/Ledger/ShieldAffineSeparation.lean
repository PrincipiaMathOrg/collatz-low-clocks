import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineThreshold

/- Shield affine separation companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): two affine classes are
   separated on a whole finite window iff they are separated at
   the two endpoints, with a uniform rational gap given by the
   smaller endpoint gap. The finite window check is therefore two
   rational comparisons. Abstract rational algebra only; word
   realization, tree enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineSeparation

open Collatz.Community.Ledger.ShieldIntercept

/-- Endpoint separation (strict) forces separation on the window. -/
theorem lt_on_window_of_lt_endpoints {f g c d : ℚ} {lo hi a : ℕ}
    (hlo : affine f c lo < affine g d lo)
    (hhi : affine f c hi < affine g d hi)
    (h1 : lo ≤ a) (h2 : a ≤ hi) :
    affine f c a < affine g d a := by
  unfold affine at *
  have hc1 : (lo : ℚ) ≤ a := by exact_mod_cast h1
  have hc2 : (a : ℚ) ≤ hi := by exact_mod_cast h2
  rcases le_total 0 (d - c) with hs | hs
  · have hmul : 0 ≤ (d - c) * ((a : ℚ) - lo) :=
      mul_nonneg hs (by linarith)
    linarith
  · have hmul : 0 ≤ (c - d) * ((hi : ℚ) - a) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- Endpoint separation (non-strict) forces separation on the window. -/
theorem le_on_window_of_le_endpoints {f g c d : ℚ} {lo hi a : ℕ}
    (hlo : affine f c lo ≤ affine g d lo)
    (hhi : affine f c hi ≤ affine g d hi)
    (h1 : lo ≤ a) (h2 : a ≤ hi) :
    affine f c a ≤ affine g d a := by
  unfold affine at *
  have hc1 : (lo : ℚ) ≤ a := by exact_mod_cast h1
  have hc2 : (a : ℚ) ≤ hi := by exact_mod_cast h2
  rcases le_total 0 (d - c) with hs | hs
  · have hmul : 0 ≤ (d - c) * ((a : ℚ) - lo) :=
      mul_nonneg hs (by linarith)
    linarith
  · have hmul : 0 ≤ (c - d) * ((hi : ℚ) - a) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- The gap on the window is at least the smaller endpoint gap. -/
theorem min_endpoint_gap_le {f g c d : ℚ} {lo hi a : ℕ}
    (h1 : lo ≤ a) (h2 : a ≤ hi) :
    min (affine g d lo - affine f c lo)
        (affine g d hi - affine f c hi)
      ≤ affine g d a - affine f c a := by
  unfold affine
  have hc1 : (lo : ℚ) ≤ a := by exact_mod_cast h1
  have hc2 : (a : ℚ) ≤ hi := by exact_mod_cast h2
  rcases le_total 0 (d - c) with hs | hs
  · have hmul : 0 ≤ (d - c) * ((a : ℚ) - lo) :=
      mul_nonneg hs (by linarith)
    have hmin := min_le_left (g + d * lo - (f + c * lo))
      (g + d * hi - (f + c * hi))
    linarith
  · have hmul : 0 ≤ (c - d) * ((hi : ℚ) - a) :=
      mul_nonneg (by linarith) (by linarith)
    have hmin := min_le_right (g + d * lo - (f + c * lo))
      (g + d * hi - (f + c * hi))
    linarith

/-- Finite check, strict: separation on the whole window iff
separation at the two endpoints. -/
theorem window_all_lt_iff_endpoints {f g c d : ℚ} {lo hi : ℕ}
    (hlohi : lo ≤ hi) :
    (∀ a : ℕ, lo ≤ a → a ≤ hi → affine f c a < affine g d a) ↔
      affine f c lo < affine g d lo ∧
        affine f c hi < affine g d hi := by
  constructor
  · intro h
    exact ⟨h lo le_rfl hlohi, h hi hlohi le_rfl⟩
  · rintro ⟨hlo, hhi⟩ a h1 h2
    exact lt_on_window_of_lt_endpoints hlo hhi h1 h2

/-- Finite check, non-strict: separation on the whole window iff
separation at the two endpoints. -/
theorem window_all_le_iff_endpoints {f g c d : ℚ} {lo hi : ℕ}
    (hlohi : lo ≤ hi) :
    (∀ a : ℕ, lo ≤ a → a ≤ hi → affine f c a ≤ affine g d a) ↔
      affine f c lo ≤ affine g d lo ∧
        affine f c hi ≤ affine g d hi := by
  constructor
  · intro h
    exact ⟨h lo le_rfl hlohi, h hi hlohi le_rfl⟩
  · rintro ⟨hlo, hhi⟩ a h1 h2
    exact le_on_window_of_le_endpoints hlo hhi h1 h2

/-- Uniform gap: endpoint strict separation gives one positive
rational gap valid on the whole window. -/
theorem exists_uniform_gap {f g c d : ℚ} {lo hi : ℕ}
    (hlo : affine f c lo < affine g d lo)
    (hhi : affine f c hi < affine g d hi) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ a : ℕ, lo ≤ a → a ≤ hi →
      ε ≤ affine g d a - affine f c a := by
  refine ⟨min (affine g d lo - affine f c lo)
    (affine g d hi - affine f c hi), ?_, ?_⟩
  · exact lt_min (by linarith) (by linarith)
  · intro a h1 h2
    exact min_endpoint_gap_le h1 h2

/-- No crossing inside a separated window: equality anywhere in
the window contradicts endpoint strict separation. -/
theorem ne_on_window_of_lt_endpoints {f g c d : ℚ} {lo hi a : ℕ}
    (hlo : affine f c lo < affine g d lo)
    (hhi : affine f c hi < affine g d hi)
    (h1 : lo ≤ a) (h2 : a ≤ hi) :
    affine f c a ≠ affine g d a :=
  ne_of_lt (lt_on_window_of_lt_endpoints hlo hhi h1 h2)

end Collatz.Community.Ledger.ShieldAffineSeparation
