import Mathlib
import Collatz.Community.Ledger.IncidencePathPackage

/- [lean-i] BACKUP do-not-submit until IncidencePathPackage
   lands (one in-flight check discipline, driver v7 stage
   order). Endpoint-column consumer (lean-0bbef7abaf72):
   if each first-layer column sum is the unit column at its
   own index plus either zero (grounded endpoint) or a unit
   column at a strictly smaller index -- exactly the
   telescoped request-path column of n-5b68e2accf after
   grounding -- then distinct first-layer labels, distinct
   second-layer labels, both determinants nonzero and an
   incident permutation follow in one step. Abstract only:
   components, actual requests/pivots, incidence
   identification and StepOnS NOT established. -/

namespace IncidenceEndpointPackage

open Matrix

theorem exists_distinct_labels_of_endpoint_columns
    {n m l : ℕ} {α β : Type*}
    (f : Fin n → Fin m → Fin n → ZMod 2)
    (g : Fin n → Fin m → Fin l → Fin n → ZMod 2)
    (F : α → Fin n → ZMod 2)
    (H : β → Fin n → ZMod 2)
    (ρ : Fin m → α)
    (π : Fin m → Fin l → β)
    (hf : ∀ j k, f j k = F (ρ k) ∨ f j k = 0)
    (hg : ∀ j k t, g j k t = H (π k t) ∨ g j k t = 0)
    (hfg : ∀ j k i, f j k i = ∑ t, g j k t i)
    (e : Fin n → Fin n → ZMod 2)
    (he : ∀ j, e j = 0 ∨
      ∃ b : Fin n, b < j ∧ e j = Pi.single b 1)
    (hcol : ∀ j i, (∑ k, f j k i)
      = (Pi.single j 1 : Fin n → ZMod 2) i + e j i) :
    ∃ c : Fin n → Fin m, ∃ d : Fin n → Fin l,
      ∃ σ : Equiv.Perm (Fin n),
      (Matrix.of fun i j => f j (c j) i).det ≠ 0 ∧
      (Matrix.of fun i j => g j (c j) (d j) i).det ≠ 0 ∧
      Function.Injective (fun j => ρ (c j)) ∧
      Function.Injective (fun j => π (c j) (d j)) ∧
      (∀ i : Fin n, g i (c i) (d i) (σ i) ≠ 0) := by
  have he_coord : ∀ j i : Fin n, j ≤ i → e j i = 0 ∨
      (j = i ∧ e j i = 0) := by
    intro j i hji
    rcases he j with h0 | ⟨b, hb, hbe⟩
    · left
      rw [h0]
      rfl
    · left
      rw [hbe]
      have hbi : b ≠ i := by
        intro h
        rw [← h] at hji
        exact absurd (lt_of_lt_of_le hb hji) (lt_irrefl b)
      simp [Pi.single_apply, hbi]
  have hupper : ∀ i j : Fin n, j < i →
      (∑ k, f j k i) = 0 := by
    intro i j hji
    rw [hcol j i]
    have hne : j ≠ i := ne_of_lt hji
    rcases he_coord j i (le_of_lt hji) with h0 | ⟨-, h0⟩ <;>
      simp [Pi.single_apply, hne, h0]
  have hdiag : ∀ i : Fin n, (∑ k, f i k i) = 1 := by
    intro i
    rw [hcol i i]
    rcases he_coord i i (le_refl i) with h0 | ⟨-, h0⟩ <;>
      simp [Pi.single_apply, h0]
  exact IncidencePathPackage.exists_distinct_labels_of_triangular_path_sums
    f g F H ρ π hf hg hfg hupper hdiag

/-- Fully grounded form: every path endpoint outside the
    retained set is grounded to zero, so each column sum is
    exactly its own unit column. -/
theorem exists_distinct_labels_of_grounded_columns
    {n m l : ℕ} {α β : Type*}
    (f : Fin n → Fin m → Fin n → ZMod 2)
    (g : Fin n → Fin m → Fin l → Fin n → ZMod 2)
    (F : α → Fin n → ZMod 2)
    (H : β → Fin n → ZMod 2)
    (ρ : Fin m → α)
    (π : Fin m → Fin l → β)
    (hf : ∀ j k, f j k = F (ρ k) ∨ f j k = 0)
    (hg : ∀ j k t, g j k t = H (π k t) ∨ g j k t = 0)
    (hfg : ∀ j k i, f j k i = ∑ t, g j k t i)
    (hcol : ∀ j i, (∑ k, f j k i)
      = (Pi.single j 1 : Fin n → ZMod 2) i) :
    ∃ c : Fin n → Fin m, ∃ d : Fin n → Fin l,
      ∃ σ : Equiv.Perm (Fin n),
      (Matrix.of fun i j => f j (c j) i).det ≠ 0 ∧
      (Matrix.of fun i j => g j (c j) (d j) i).det ≠ 0 ∧
      Function.Injective (fun j => ρ (c j)) ∧
      Function.Injective (fun j => π (c j) (d j)) ∧
      (∀ i : Fin n, g i (c i) (d i) (σ i) ≠ 0) :=
  exists_distinct_labels_of_endpoint_columns
    f g F H ρ π hf hg hfg (fun _ => 0)
    (fun _ => Or.inl rfl)
    (fun j i => by rw [hcol j i]; simp)

end IncidenceEndpointPackage
