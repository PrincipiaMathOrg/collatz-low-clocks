import Mathlib

/-!
# The cycle product identity modulo 9

`Π_{x∈A} (3x+1) ≡ 1 + 3 Σ_{x∈A} x (mod 9)` for every finite set. For a cycle
(`f` permutes `A`, `3x+1 = 2^(e x) f x`) this gives
`2^S · Π x ≡ 1 + 3 Σ x (mod 9)`, `S = Σ e`.
-/

namespace CollatzConjecture.CycleNineCongruence

open Finset

theorem prod_mod_nine (A : Finset ℕ) :
    (∏ x ∈ A, (3 * x + 1)) % 9 = (1 + 3 * ∑ x ∈ A, x) % 9 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, Nat.mul_mod, ih, ← Nat.mul_mod]
    have : (3 * a + 1) * (1 + 3 * ∑ x ∈ s, x) =
        (1 + 3 * (a + ∑ x ∈ s, x)) + 9 * (a * ∑ x ∈ s, x) := by ring
    rw [this, Nat.add_mul_mod_self_left]

theorem cycle_mod_nine {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x) :
    (2 ^ (∑ x ∈ A, e x) * ∏ x ∈ A, x) % 9 = (1 + 3 * ∑ x ∈ A, x) % 9 := by
  have himg : A.image f = A := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact hA x hx
    · rw [card_image_of_injOn injA]
  have hpf : ∏ x ∈ A, f x = ∏ x ∈ A, x := by
    calc ∏ x ∈ A, f x = ∏ y ∈ A.image f, y := (Finset.prod_image (f := id) injA).symm
      _ = ∏ x ∈ A, x := by rw [himg]
  have hP : ∏ x ∈ A, (3 * x + 1) = 2 ^ (∑ x ∈ A, e x) * ∏ x ∈ A, x := by
    rw [prod_congr rfl he, prod_mul_distrib, prod_pow_eq_pow_sum, hpf]
  rw [← hP]
  exact prod_mod_nine A

end CollatzConjecture.CycleNineCongruence
