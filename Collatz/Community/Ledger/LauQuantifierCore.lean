import Mathlib

/-!
# LAU quantifier core: all-large-scales vs subsequence atoms (n-c31a3499b9)

Abstract form for a normalized sequence `a j` (think `min(U_j, V_j) / N_j`):
* `AtomAllLarge a`: `∃ δ > 0, ∃ J, ∀ j ≥ J, δ ≤ a j` (liminf > 0).
* `AtomSubseq a`: `∃ δ > 0, ∀ J, ∃ j ≥ J, δ ≤ a j` (limsup > 0).
* `LiminfZero a`: `∀ ε > 0, ∀ J, ∃ j ≥ J, a j < ε` (liminf decay).

`atomAllLarge_not_liminfZero`: an atom at all large scales contradicts liminf decay.
`sparse_countermodel`: the sequence `δ` on even `j` and `0` on odd `j` has a subsequence
atom and liminf zero, so a subsequence atom does not contradict liminf decay.
No dynamics or verification of LAU is claimed.
-/

namespace LauQuantifierCore

def AtomAllLarge (a : ℕ → ℝ) : Prop := ∃ δ > 0, ∃ J, ∀ j ≥ J, δ ≤ a j

def AtomSubseq (a : ℕ → ℝ) : Prop := ∃ δ > 0, ∀ J, ∃ j ≥ J, δ ≤ a j

def LiminfZero (a : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ J, ∃ j ≥ J, a j < ε

theorem atomAllLarge_not_liminfZero (a : ℕ → ℝ) (h : AtomAllLarge a) : ¬ LiminfZero a := by
  rintro hz
  obtain ⟨δ, hδ, J, hJ⟩ := h
  obtain ⟨j, hj, hlt⟩ := hz δ hδ J
  exact absurd (hJ j hj) (not_le.mpr hlt)

theorem atomAllLarge_subseq (a : ℕ → ℝ) (h : AtomAllLarge a) : AtomSubseq a := by
  obtain ⟨δ, hδ, J, hJ⟩ := h
  exact ⟨δ, hδ, fun J' => ⟨max J J', le_max_right _ _, hJ _ (le_max_left _ _)⟩⟩

/-- The sparse countermodel: `δ` at even scales, `0` at odd scales. -/
noncomputable def sparse (δ : ℝ) (j : ℕ) : ℝ := if j % 2 = 0 then δ else 0

theorem sparse_countermodel (δ : ℝ) (hδ : 0 < δ) :
    AtomSubseq (sparse δ) ∧ LiminfZero (sparse δ) ∧ ¬ AtomAllLarge (sparse δ) := by
  have hsub : AtomSubseq (sparse δ) := by
    refine ⟨δ, hδ, fun J => ⟨2 * J, by omega, ?_⟩⟩
    simp [sparse]
  have hzero : LiminfZero (sparse δ) := by
    intro ε hε J
    refine ⟨2 * J + 1, by omega, ?_⟩
    have : (2 * J + 1) % 2 ≠ 0 := by omega
    simp only [sparse, if_neg this]
    exact hε
  exact ⟨hsub, hzero, fun h => atomAllLarge_not_liminfZero _ h hzero⟩

end LauQuantifierCore
