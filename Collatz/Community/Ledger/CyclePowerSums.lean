import Mathlib

/-!
# Power-sum identities for cycles

If `f` permutes the finite set `A` and `3x+1 = 2^(e x) f x`, then for every `j`:
`Σ_{x∈A} (2^(j·e x) - 3^j) f(x)^j = Σ_{x∈A} ((3x+1)^j - (3x)^j)` (in `ℤ`).
`j = 1` is `CycleWeightedSum.weighted` (`= K`); `j = 2` gives
`Σ (4^e - 9) f(x)^2 = 6 Σ x + K`.
-/

namespace CollatzConjecture.CyclePowerSums

open Finset

theorem sum_comp_perm {A : Finset ℕ} {f : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (g : ℕ → ℤ) : ∑ x ∈ A, g (f x) = ∑ x ∈ A, g x := by
  have himg : A.image f = A := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact hA x hx
    · rw [card_image_of_injOn injA]
  calc ∑ x ∈ A, g (f x) = ∑ y ∈ A.image f, g y := (Finset.sum_image (f := g) injA).symm
    _ = ∑ x ∈ A, g x := by rw [himg]

theorem power_sum {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x) (j : ℕ) :
    ∑ x ∈ A, ((2 : ℤ) ^ (j * e x) - 3 ^ j) * (f x : ℤ) ^ j =
      ∑ x ∈ A, ((3 * (x : ℤ) + 1) ^ j - (3 * (x : ℤ)) ^ j) := by
  have h1 : ∑ x ∈ A, (2 : ℤ) ^ (j * e x) * (f x : ℤ) ^ j =
      ∑ x ∈ A, (3 * (x : ℤ) + 1) ^ j := by
    apply sum_congr rfl
    intro x hx
    have : (3 * (x : ℤ) + 1) = 2 ^ e x * f x := by exact_mod_cast he x hx
    rw [this, mul_pow, ← pow_mul, mul_comm (e x) j]
  have h2 : ∑ x ∈ A, (3 : ℤ) ^ j * (f x : ℤ) ^ j = ∑ x ∈ A, (3 * (x : ℤ)) ^ j := by
    have := sum_comp_perm hA injA (fun y => (3 : ℤ) ^ j * (y : ℤ) ^ j)
    rw [this]
    apply sum_congr rfl
    intro x _; rw [mul_pow]
  rw [show ∑ x ∈ A, ((2 : ℤ) ^ (j * e x) - 3 ^ j) * (f x : ℤ) ^ j =
      ∑ x ∈ A, (2 : ℤ) ^ (j * e x) * (f x : ℤ) ^ j -
        ∑ x ∈ A, (3 : ℤ) ^ j * (f x : ℤ) ^ j by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro x _; ring]
  rw [h1, h2, sum_sub_distrib]

end CollatzConjecture.CyclePowerSums
