import Collatz.Ledger.RawExitAncestorCount

/-! # Covering height cutoffs by short returns of heavy exit candidates -/

namespace CollatzConjecture

open Finset Function
open scoped BigOperators Classical

/-- A tested positive-time return at height at most `z + width z` confines the
possible exit cutoffs for `z` to the half-open interval `[z, z + width z)`. -/
theorem rawExitCutoff_mem_Ico_of_return {X H z t w : ℕ}
    (hexit : ExitCandidate X H z) (ht : 0 < t) (hclock : t ≤ H)
    (hheight : collatzStep^[t] z ≤ z + w) : X ∈ Ico z (z + w) := by
  have hbefore := hexit.2.2.2 (t - 1) (by omega)
  have htime : t - 1 + 1 = t := by omega
  rw [htime] at hbefore
  exact mem_Ico.mpr ⟨hexit.1, lt_of_lt_of_le hbefore hheight⟩

/-- Each heavy candidate contributes at most its own return width to the
number of bad cutoffs. Possible overlap between the intervals is allowed. -/
theorem rawExit_heavyCutoffs_card_le (H : ℕ → ℕ) (ε : ℝ)
    (cutoffs roots : Finset ℕ) (width : ℕ → ℕ)
    (hcover : ∀ X ∈ cutoffs, ∀ z, ExitCandidate X (H X) z →
      ε ≤ oddPredecessorFraction z X → z ∈ roots ∧
      ∃ t, 0 < t ∧ t ≤ H X ∧ collatzStep^[t] z ≤ z + width z) :
    ((cutoffs.filter fun X => ∃ z, ExitCandidate X (H X) z ∧
      ε ≤ oddPredecessorFraction z X).card) ≤ ∑ z ∈ roots, width z := by
  classical
  let covered := roots.biUnion (fun z => Ico z (z + width z))
  calc
    _ ≤ covered.card := by
      apply card_le_card
      intro X hX
      obtain ⟨hcutoff, z, hexit, hheavy⟩ := mem_filter.mp hX
      obtain ⟨hroot, t, ht, hclock, hheight⟩ := hcover X hcutoff z hexit hheavy
      apply mem_biUnion.mpr
      exact ⟨z, hroot, rawExitCutoff_mem_Ico_of_return hexit ht hclock hheight⟩
    _ ≤ ∑ z ∈ roots, (Ico z (z + width z)).card := card_biUnion_le
    _ = ∑ z ∈ roots, width z := by simp [Nat.card_Ico]

/-- A finite band has a good cutoff if its size exceeds the sum of the heavy
targets' tested return widths. -/
theorem exists_rawExit_goodCutoff_of_width_sum_lt (H : ℕ → ℕ) (ε : ℝ)
    (cutoffs roots : Finset ℕ) (width : ℕ → ℕ)
    (hbudget : (∑ z ∈ roots, width z) < cutoffs.card)
    (hcover : ∀ X ∈ cutoffs, ∀ z, ExitCandidate X (H X) z →
      ε ≤ oddPredecessorFraction z X → z ∈ roots ∧
      ∃ t, 0 < t ∧ t ≤ H X ∧ collatzStep^[t] z ≤ z + width z) :
    ∃ X ∈ cutoffs, ∀ z, ExitCandidate X (H X) z → oddPredecessorFraction z X < ε := by
  classical
  by_contra hnone
  have hsubset : cutoffs ⊆ cutoffs.filter (fun X => ∃ z, ExitCandidate X (H X) z ∧
      ε ≤ oddPredecessorFraction z X) := by
    intro X hX
    apply mem_filter.mpr
    refine ⟨hX, ?_⟩
    by_contra hnoHeavy
    exact hnone ⟨X, hX, fun z hz => lt_of_not_ge (fun hm => hnoHeavy ⟨z, hz, hm⟩)⟩
  exact (not_le_of_gt hbudget)
    ((card_le_card hsubset).trans (rawExit_heavyCutoffs_card_le H ε cutoffs roots width hcover))

/-- Cofinal finite cutoff bands with a strict heavy-return coverage budget
exclude divergence via the verified raw odd-ancestor criterion. -/
theorem noDivergentOrbit_of_rawExitCutoffCover (H : ℕ → ℕ)
    (hcover : ∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
      ∃ (cutoffs roots : Finset ℕ) (width : ℕ → ℕ),
      (∀ X ∈ cutoffs, R ≤ X) ∧ (∑ z ∈ roots, width z) < cutoffs.card ∧
      ∀ X ∈ cutoffs, ∀ z, ExitCandidate X (H X) z →
        ε ≤ oddPredecessorFraction z X → z ∈ roots ∧
        ∃ t, 0 < t ∧ t ≤ H X ∧ collatzStep^[t] z ≤ z + width z) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_small_rawOddExitAncestorCounts H
  intro ε hε R
  obtain ⟨cutoffs, roots, width, hmin, hbudget, hreturns⟩ := hcover ε hε R
  obtain ⟨X, hX, hgood⟩ :=
    exists_rawExit_goodCutoff_of_width_sum_lt H ε cutoffs roots width hbudget hreturns
  exact ⟨X, hmin X hX, hgood⟩

/-- In an octave, a common tested return width times the number of heavy roots
is enough when that product is smaller than the lower endpoint. -/
theorem noDivergentOrbit_of_rawExitOctaveCover (H : ℕ → ℕ)
    (hcover : ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ Y ≥ R,
      ∃ (roots : Finset ℕ) (W : ℕ), roots.card * W < Y ∧
      ∀ X, Y ≤ X → X < 2 * Y → ∀ z, ExitCandidate X (H X) z →
        ε ≤ oddPredecessorFraction z X → z ∈ roots ∧
        ∃ t, 0 < t ∧ t ≤ H X ∧ collatzStep^[t] z ≤ z + W) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_rawExitCutoffCover H
  intro ε hε R
  obtain ⟨Y, hYR, roots, W, hbudget, hreturns⟩ := hcover ε hε R
  refine ⟨Ico Y (2 * Y), roots, fun _ => W, ?_, ?_, ?_⟩
  · exact fun _ hX => hYR.trans (mem_Ico.mp hX).1
  · have hcard : (Ico Y (2 * Y)).card = Y := by
      rw [Nat.card_Ico]
      omega
    rw [hcard]
    simpa [mul_comm] using hbudget
  · intro X hX
    exact hreturns X (mem_Ico.mp hX).1 (mem_Ico.mp hX).2

#print axioms rawExitCutoff_mem_Ico_of_return
#print axioms rawExit_heavyCutoffs_card_le
#print axioms exists_rawExit_goodCutoff_of_width_sum_lt
#print axioms noDivergentOrbit_of_rawExitCutoffCover
#print axioms noDivergentOrbit_of_rawExitOctaveCover

end CollatzConjecture
