import Mathlib
import Collatz.Community.Ledger.TernaryPairDissociation

/-!
# Exact additive energy `E₂(A) = 6^t` of the ternary pair family (n-72b0cdcecf §1)

`A = {∑_{j∈S} Δ_j : S ⊆ [t]}` with `Δ_j = 3^(a+j) u_j`, `3 ∤ u_j`, `a + t ≤ n`.
A quadruple of subsets is encoded as `f : Fin t → Fin 2 × Fin 2 × Fin 2 × Fin 2`.
-/

namespace CollatzConjecture.TernaryPairDissociation


open Finset

/-- Quadruples per coordinate with `s₁ + s₂ = r₁ + r₂`: there are `1 + 4 + 1 = 6`. -/
def cell : Finset (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  univ.filter fun q => q.1.val + q.2.1.val = q.2.2.1.val + q.2.2.2.val

theorem card_cell : cell.card = 6 := by decide

/-- Extend a `Fin t`-indexed coordinate to `ℕ → ℤ` (zero outside `[0,t)`). -/
def ext {t : ℕ} (g : Fin t → Fin 2) (j : ℕ) : ℤ := if h : j < t then ((g ⟨j, h⟩).val : ℤ) else 0

/-- Additive energy `#{x₁ + x₂ ≡ y₁ + y₂ (mod 3^n)}` of the subset sums of `Δ_j = 3^(a+j) u_j`. -/
def energy (t a n : ℕ) (u : ℕ → ℤ) : ℕ :=
  (univ.filter fun f : Fin t → Fin 2 × Fin 2 × Fin 2 × Fin 2 =>
    (∑ j ∈ range t, (ext (fun i => (f i).1) j + ext (fun i => (f i).2.1) j) *
        (3 ^ (a + j) * u j) : ℤ) ≡
      ∑ j ∈ range t, (ext (fun i => (f i).2.2.1) j + ext (fun i => (f i).2.2.2) j) *
        (3 ^ (a + j) * u j) [ZMOD 3 ^ n]).card

theorem ext_01 {t : ℕ} (g : Fin t → Fin 2) (j : ℕ) : ext g j = 0 ∨ ext g j = 1 := by
  unfold ext; split_ifs with h
  · have h2 := (g ⟨j, h⟩).isLt
    obtain hv | hv : (g ⟨j, h⟩).val = 0 ∨ (g ⟨j, h⟩).val = 1 := by omega
    · left; rw [hv]; rfl
    · right; rw [hv]; rfl
  · exact Or.inl rfl

/-- `E₂(A) = 6^t` exactly. -/
theorem energy_eq {t a n : ℕ} (htn : a + t ≤ n) {u : ℕ → ℤ}
    (hu : ∀ j < t, ¬ (3 : ℤ) ∣ u j) : energy t a n u = 6 ^ t := by
  unfold energy
  have hfil : (univ.filter fun f : Fin t → Fin 2 × Fin 2 × Fin 2 × Fin 2 =>
      (∑ j ∈ range t, (ext (fun i => (f i).1) j + ext (fun i => (f i).2.1) j) *
          (3 ^ (a + j) * u j) : ℤ) ≡
        ∑ j ∈ range t, (ext (fun i => (f i).2.2.1) j + ext (fun i => (f i).2.2.2) j) *
          (3 ^ (a + j) * u j) [ZMOD 3 ^ n]) = Fintype.piFinset fun _ => cell := by
    ext f
    rw [mem_filter, Fintype.mem_piFinset,
      pair_sum_iff htn hu (fun j _ => ⟨ext_01 _ j, ext_01 _ j, ext_01 _ j, ext_01 _ j⟩)]
    simp only [mem_univ, true_and, cell, mem_filter]
    constructor
    · intro h i
      have := h i.val i.isLt
      simp only [ext, dif_pos i.isLt] at this
      exact_mod_cast this
    · intro h j hj
      have := h ⟨j, hj⟩
      simp only [ext, dif_pos hj]
      exact_mod_cast this
  rw [hfil, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_cell]

end CollatzConjecture.TernaryPairDissociation
