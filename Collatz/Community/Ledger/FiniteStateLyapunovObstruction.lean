import Mathlib

namespace CollatzConjecture.FiniteStateLyapunovObstruction

open Finset

/-- A correction depending only on the residue of `n` modulo a positive
modulus `M` is periodic with period `M`.  In the intended application
`M = 2 ^ a * 3 ^ b`; positivity is the only property used here. -/
theorem residue_correction_periodic {M : ℕ} (f : ℕ → ℝ) (n : ℕ) :
    f ((n + M) % M) = f (n % M) := by
  rw [Nat.add_mod_right]

/-- Such a finite-state correction is bounded above by the sum of the
absolute values of its finitely many residue values. -/
theorem residue_correction_le_sum {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ)
    (n : ℕ) :
    f (n % M) ≤ ∑ r ∈ Finset.range M, |f r| := by
  have hmem : n % M ∈ Finset.range M :=
    Finset.mem_range.mpr (Nat.mod_lt n hM)
  calc
    f (n % M) ≤ |f (n % M)| := le_abs_self _
    _ ≤ ∑ r ∈ Finset.range M, |f r| :=
        Finset.single_le_sum (fun r _ => abs_nonneg (f r)) hmem

/-- The absolute value of a finite-state correction has the same finite
bound. -/
theorem abs_residue_correction_le_sum {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ)
    (n : ℕ) :
    |f (n % M)| ≤ ∑ r ∈ Finset.range M, |f r| := by
  have hmem : n % M ∈ Finset.range M :=
    Finset.mem_range.mpr (Nat.mod_lt n hM)
  exact Finset.single_le_sum (fun r _ => abs_nonneg (f r)) hmem

/-- Consequently the change in the correction between any two states is
at most twice that finite bound: a finite-state term cannot supply an
arbitrarily large potential drop. -/
theorem residue_correction_change_le {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ)
    (x y : ℕ) :
    |f (x % M) - f (y % M)| ≤
      2 * ∑ r ∈ Finset.range M, |f r| := by
  calc
    |f (x % M) - f (y % M)|
        ≤ |f (x % M)| + |f (y % M)| := abs_sub _ _
    _ ≤ (∑ r ∈ Finset.range M, |f r|) +
          ∑ r ∈ Finset.range M, |f r| :=
        add_le_add (abs_residue_correction_le_sum hM f x)
          (abs_residue_correction_le_sum hM f y)
    _ = 2 * ∑ r ∈ Finset.range M, |f r| := by ring

/-- Abstract depth-floor obstruction: if the required deficit is
unbounded, no correction bounded above by a fixed constant covers it at
every index.  The unbounded-deficit statement for a concrete Collatz
depth floor is an explicit hypothesis here, not asserted. -/
theorem bounded_correction_cannot_cover_unbounded
    {correction deficit : ℕ → ℝ}
    (hcorrection : ∃ B : ℝ, ∀ k, correction k ≤ B)
    (hdeficit : ∀ B : ℝ, ∃ k, B < deficit k) :
    ∃ k, correction k < deficit k := by
  obtain ⟨B, hB⟩ := hcorrection
  obtain ⟨k, hk⟩ := hdeficit B
  exact ⟨k, lt_of_le_of_lt (hB k) hk⟩

/-- Combined form for a correction depending only on `n % M`: against an
unbounded deficit there is an index where the correction is strictly
below the deficit. -/
theorem residue_correction_cannot_cover_unbounded
    {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ) {deficit : ℕ → ℝ}
    (hdeficit : ∀ B : ℝ, ∃ k, B < deficit k) :
    ∃ k, f (k % M) < deficit k :=
  bounded_correction_cannot_cover_unbounded
    ⟨∑ r ∈ Finset.range M, |f r|,
      fun k => residue_correction_le_sum hM f k⟩
    hdeficit

end CollatzConjecture.FiniteStateLyapunovObstruction
