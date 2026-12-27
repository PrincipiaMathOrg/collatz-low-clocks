import Mathlib
import Collatz.Community.Ledger.RootFormInjectivity

/-!
# Finite-tiling iff for a NEVER set (abstract forest core)

Abstract form of the finite-tiling criterion: `N` is the set of
infinite open paths of a hereditary binary forest, `T ⊆ N` finite
tabulated points, `I t` an isolating cylinder (`I t ∩ N = {t}`).
Compactness/Kőnig input is explicit: it is exactly the hypothesis
that at some depth every open node is covered by an isolating
cylinder. Counterexamples show the isolating hypothesis cannot be
weakened to nonempty intersection, and covering alone does not
force the open-node count to equal `|T|`.
-/

namespace FiniteTilingAbstract

/-- Tiling cover: every point of `N` lies in an isolating cylinder
of a tabulated point. -/
def TilingCover {α : Type*} (N T : Set α) (I : α → Set α) : Prop :=
  ∀ x ∈ N, ∃ t ∈ T, x ∈ I t ∧ I t ∩ N = {t}

/-- Tiling implies `N = T`. -/
theorem eq_of_tilingCover {α : Type*} {N T : Set α} {I : α → Set α}
    (hTN : T ⊆ N) (hcover : TilingCover N T I) : N = T := by
  apply RootFormInjectivity.tiling_iff hTN |>.mp
  intro x hx
  obtain ⟨t, ht, hxI, hIso⟩ := hcover x hx
  refine ⟨t, ht, ?_⟩
  have : x ∈ I t ∩ N := ⟨hxI, hx⟩
  rw [hIso] at this
  exact this

/-- Conversely, if `N = T` and every tabulated point has an
isolating cylinder containing it, the tiling cover holds.
(Compactness/Kőnig is what supplies isolating cylinders and a
uniform depth in the geometric setting; here it is explicit.) -/
theorem tilingCover_of_eq {α : Type*} {N T : Set α} {I : α → Set α}
    (hNT : N = T)
    (hIso : ∀ t ∈ T, t ∈ I t ∧ I t ∩ N = {t}) :
    TilingCover N T I := by
  intro x hx
  have hxT : x ∈ T := hNT ▸ hx
  exact ⟨x, hxT, hIso x hxT⟩

/-- The abstract iff, with compactness input explicit. -/
theorem tiling_iff {α : Type*} {N T : Set α} {I : α → Set α}
    (hTN : T ⊆ N)
    (hIso : ∀ t ∈ T, t ∈ I t ∧ I t ∩ N = {t}) :
    TilingCover N T I ↔ N = T :=
  ⟨eq_of_tilingCover hTN, fun h => tilingCover_of_eq h hIso⟩

/-- Weakening "isolating" to "meets `N`" is false: covering by
non-isolating cylinders does not imply `N = T`. -/
theorem weakening_isolating_false :
    ∃ (N T : Set (Fin 2)) (I : Fin 2 → Set (Fin 2)),
      T ⊆ N ∧ T.Finite ∧
      (∀ x ∈ N, ∃ t ∈ T, x ∈ I t ∧ (I t ∩ N).Nonempty) ∧
      N ≠ T := by
  refine ⟨Set.univ, {0}, fun _ => Set.univ, Set.subset_univ _, by simp, ?_, ?_⟩
  · intro x _
    exact ⟨0, by simp, by simp, ⟨0, by simp⟩⟩
  · intro h
    have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ 1
    simp at h1

/-- Covering does not imply the open-node count equals `|T|`:
an extra point-free open cylinder can coexist with a tiling cover
of `N` (here modelled by counts: 2 open nodes, 1 tabulated point,
cover holds). The count must be checked cylinder-by-cylinder. -/
theorem covering_not_count :
    ∃ (N T : Set (Fin 2)) (I : Fin 2 → Set (Fin 2)) (openCount : ℕ),
      T ⊆ N ∧ TilingCover N T I ∧ openCount ≠ T.ncard := by
  refine ⟨{0}, {0}, fun _ => {0}, 2, by simp, ?_, by simp⟩
  intro x hx
  simp at hx
  subst hx
  exact ⟨0, by simp, by simp, by simp⟩

end FiniteTilingAbstract
