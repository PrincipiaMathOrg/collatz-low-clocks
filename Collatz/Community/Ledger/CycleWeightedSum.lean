import Mathlib
import Collatz.Community.Ledger.CycleMaxResidue

/-!
# A weighted sum identity for cycles

If `f` permutes the finite set `A` and `3x+1 = 2^(e x) f x`, then `Σ f x = Σ x`, so
`Σ_x 2^(e x) f(x) = 3 Σ x + K` and
`Σ_{x∈A} (2^(e x) - 3) f(x) = K` (in `ℤ`).
States with `e = 1` contribute `-f(x)`, the others at least `+f(x)`: so
`Σ_{e=1} f(x) < Σ_{e≥2} (2^e - 3) f(x)`.
-/

namespace CollatzConjecture.CycleWeightedSum

open Finset

theorem sum_perm {A : Finset ℕ} {f : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) : ∑ x ∈ A, f x = ∑ x ∈ A, x := by
  have himg : A.image f = A := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact hA x hx
    · rw [card_image_of_injOn injA]
  calc ∑ x ∈ A, f x = ∑ y ∈ A.image f, y := (Finset.sum_image (f := id) injA).symm
    _ = ∑ x ∈ A, x := by rw [himg]

theorem weighted {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x) :
    ∑ x ∈ A, ((2 : ℤ) ^ e x - 3) * (f x : ℤ) = A.card := by
  have h1 : ∑ x ∈ A, ((2 : ℤ) ^ e x * f x) = ∑ x ∈ A, (3 * (x : ℤ) + 1) := by
    apply sum_congr rfl
    intro x hx
    exact_mod_cast (he x hx).symm
  have h2 : ∑ x ∈ A, (f x : ℤ) = ∑ x ∈ A, (x : ℤ) := by
    have := sum_perm hA injA
    have h' : ((∑ x ∈ A, f x : ℕ) : ℤ) = ((∑ x ∈ A, x : ℕ) : ℤ) := by rw [this]
    push_cast at h'
    exact h'
  have h3 : ∑ x ∈ A, ((2 : ℤ) ^ e x - 3) * (f x : ℤ) =
      ∑ x ∈ A, ((2 : ℤ) ^ e x * f x) - 3 * ∑ x ∈ A, (f x : ℤ) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _; ring
  rw [h3, h1, h2, sum_add_distrib, ← mul_sum]
  simp

end CollatzConjecture.CycleWeightedSum
