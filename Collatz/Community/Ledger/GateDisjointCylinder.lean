import Mathlib.Tactic

namespace CollatzConjecture.GateDisjointCylinder

theorem no_finite_cover {ι α : Type*} (φ : ℕ → α) (S G : α → Prop)
    (Cover : ι → α → Prop)
    (hsub : ∀ i x, Cover i x → G x)
    (hfull : ∀ k, k % 177147 = 1 → S (φ k))
    (hdisj : ∀ k, k % 177147 = 1 → ¬ G (φ k))
    (F : Finset ι) :
    ¬ ∀ k, k % 177147 = 1 → ∃ i ∈ F, Cover i (φ k) := by
  intro hcover
  obtain ⟨i, _hi, hcov⟩ := hcover 1 (by norm_num)
  exact hdisj 1 (by norm_num) (hsub i (φ 1) hcov)

theorem uncovered_exists {α : Type*} (φ : ℕ → α) (S G : α → Prop)
    (hfull : ∀ k, k % 177147 = 1 → S (φ k))
    (hdisj : ∀ k, k % 177147 = 1 → ¬ G (φ k)) :
    ∃ x, S x ∧ ¬ G x :=
  ⟨φ 1, hfull 1 (by norm_num), hdisj 1 (by norm_num)⟩

end CollatzConjecture.GateDisjointCylinder
