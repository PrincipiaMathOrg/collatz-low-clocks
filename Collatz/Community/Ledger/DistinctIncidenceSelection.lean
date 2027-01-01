import Collatz.Community.Ledger.IncidenceSelectionCore

open Matrix
namespace DistinctIncidenceSelection
variable {n : ℕ} {C P : Type*}

/-- Distinct columns of a nonsingular matrix cannot have the same label. -/
theorem labels_injective (v : C → Fin n → ZMod 2) (c : Fin n → C)
    (h : (Matrix.of fun i j => v (c j) i).det ≠ 0) :
    Function.Injective c := by
  intro i j hij
  by_contra hne
  apply h
  apply Matrix.det_zero_of_column_eq hne
  intro k
  simp only [Matrix.of_apply]
  rw [hij]

set_option maxHeartbeats 0 in
/-- Two successive finite expansions select distinct labels at both stages. -/
theorem select_distinct {m l : ℕ}
    (v : C → Fin n → ZMod 2) (w : P → Fin n → ZMod 2)
    (req : Fin n → Fin m → C) (piv : Fin n → Fin m → Fin l → P)
    (hex : ∀ j k i, v (req j k) i = ∑ t, w (piv j k t) i)
    (h : (Matrix.of fun i j => ∑ k, v (req j k) i).det ≠ 0) :
    ∃ c : Fin n → Fin m, ∃ d : Fin n → Fin l,
      Function.Injective (fun j => req j (c j)) ∧
      Function.Injective (fun j => piv j (c j) (d j)) ∧
      (Matrix.of fun i j => w (piv j (c j) (d j)) i).det ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := IncidenceSelectionCore.exists_choice_det_ne_zero
    (fun j k i => v (req j k) i) h
  have hc' : (Matrix.of fun i j => ∑ t, w (piv j (c j) t) i).det ≠ 0 := by
    have he : (Matrix.of fun i j => ∑ t, w (piv j (c j) t) i) =
        Matrix.of (fun i j => v (req j (c j)) i) := by
      ext i j
      simp only [Matrix.of_apply]
      rw [← hex j (c j) i]
    rw [he]
    exact hc
  obtain ⟨d, hd⟩ := IncidenceSelectionCore.exists_choice_det_ne_zero
    (fun j t i => w (piv j (c j) t) i) hc'
  exact ⟨c, d, labels_injective v _ hc, labels_injective w _ hd, hd⟩

/-- A nonzero selected column determinant gives a permutation of incident rows. -/
theorem selected_incident {A : Fin n → P} (w : P → Fin n → ZMod 2)
    (incident : Fin n → P → Prop)
    (hw : ∀ p i, w p i ≠ 0 → incident i p)
    (h : (Matrix.of fun i j => w (A j) i).det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, incident (σ j) (A j) := by
  obtain ⟨σ, hσ⟩ := IncidenceSelectionCore.exists_perm_ne_zero_of_det_ne_zero h
  exact ⟨σ, fun j => hw _ _ (hσ j)⟩
end DistinctIncidenceSelection
