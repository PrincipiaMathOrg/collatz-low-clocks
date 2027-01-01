import Collatz.Community.Ledger.DistinctIncidenceSelection

namespace CollatzConjecture.DependentIncidence
open Matrix

set_option maxHeartbeats 0 in
/-- Choose one summand from each column of a nonsingular matrix,
allowing the number of summands to vary by column. -/
theorem choose_column {n : ℕ} {α : Fin n → Type*} [∀ j, Fintype (α j)]
    (v : (j : Fin n) → α j → Fin n → ZMod 2)
    (h : (Matrix.of fun i j => ∑ a, v j a i).det ≠ 0) :
    ∃ c : (j : Fin n) → α j, (Matrix.of fun i j => v j (c j) i).det ≠ 0 := by
  classical
  have he : (Matrix.of fun i j => ∑ a, v j a i).det =
      ∑ c : (j : Fin n) → α j, (Matrix.of fun i j => v j (c j) i).det := by
    simp only [Matrix.det_apply, Matrix.of_apply]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.prod_univ_sum, Finset.smul_sum]
    congr 1
  rw [he] at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨c, hc⟩

set_option maxHeartbeats 0 in
/-- Two dependent finite expansions preserve distinct request and pivot names. -/
theorem choose_twice {n : ℕ} {C P : Type*} {α : Fin n → Type*}
    {β : (j : Fin n) → α j → Type*}
    [∀ j, Fintype (α j)] [∀ j a, Fintype (β j a)]
    (v : C → Fin n → ZMod 2) (w : P → Fin n → ZMod 2)
    (req : (j : Fin n) → α j → C)
    (piv : (j : Fin n) → (a : α j) → β j a → P)
    (hex : ∀ j a i, v (req j a) i = ∑ b, w (piv j a b) i)
    (h : (Matrix.of fun i j => ∑ a, v (req j a) i).det ≠ 0) :
    ∃ c : (j : Fin n) → α j, ∃ d : (j : Fin n) → β j (c j),
      Function.Injective (fun j => req j (c j)) ∧
      Function.Injective (fun j => piv j (c j) (d j)) ∧
      (Matrix.of fun i j => w (piv j (c j) (d j)) i).det ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := choose_column (fun j a i => v (req j a) i) h
  have hc' : (Matrix.of fun i j => ∑ b, w (piv j (c j) b) i).det ≠ 0 := by
    have he : (Matrix.of fun i j => ∑ b, w (piv j (c j) b) i) =
        Matrix.of (fun i j => v (req j (c j)) i) := by
      ext i j
      simp only [Matrix.of_apply]
      rw [← hex j (c j) i]
    rw [he]
    exact hc
  obtain ⟨d, hd⟩ := choose_column (fun j b i => w (piv j (c j) b) i) hc'
  exact ⟨c, d, DistinctIncidenceSelection.labels_injective v _ hc,
    DistinctIncidenceSelection.labels_injective w _ hd, hd⟩

end CollatzConjecture.DependentIncidence
