import Mathlib
import Collatz.Community.Ledger.NinefoldSlope

/-!
# Rossi's determinant identity for two cycles

Rossi, part 34 §4 (n-bbcd8f9aa0), in floor-log form and without any height hypothesis. For finite
sets `A`, `B` of naturals, each mapped injectively into itself by `f`, with
`3z+1 = 2^(e z) f z`:
`K_B S_A - K_A S_B = Σ_{x∈A} Σ_{y∈B} (g(3x+1, 3y+1) - g(x, y))`, where `g(u,v) = ⌊log₂(u/v)⌋`.
Each summand is Rossi's signed crossing count for the pair `(x, y)`.

So if every summand is `≥ 0` (no reversed crossings), `S_B/K_B ≤ S_A/K_A`.
-/

namespace CollatzConjecture.NinefoldIdentity

open Finset NinefoldSlope

theorem slope_identity {A B : Finset ℕ} {f e : ℕ → ℕ}
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ y ∈ B, f y ∈ B)
    (he : ∀ z ∈ A ∪ B, 3 * z + 1 = 2 ^ e z * f z)
    (injA : Set.InjOn f A) (injB : Set.InjOn f B) :
    (B.card : ℤ) * (∑ x ∈ A, e x : ℕ) - (A.card : ℤ) * (∑ y ∈ B, e y : ℕ)
      = ∑ x ∈ A, ∑ y ∈ B, (g (3 * x + 1) (3 * y + 1) - g x y) := by
  have fpos : ∀ z ∈ A ∪ B, 0 < f z := by
    intro z hz
    rcases Nat.eq_zero_or_pos (f z) with h | h
    · have := he z hz; rw [h] at this; omega
    · exact h
  have pair : ∀ x ∈ A, ∀ y ∈ B,
      g (3 * x + 1) (3 * y + 1) = ((e x : ℤ) - e y) + g (f x) (f y) := by
    intro x hx y hy
    have hx' : x ∈ A ∪ B := mem_union_left _ hx
    have hy' : y ∈ A ∪ B := mem_union_right _ hy
    rw [he x hx', he y hy', g_pow (fpos x hx') (fpos y hy')]
  have perm : ∑ x ∈ A, ∑ y ∈ B, g (f x) (f y) = ∑ x ∈ A, ∑ y ∈ B, g x y := by
    have h1 : ∀ x, ∑ y ∈ B, g x (f y) = ∑ y ∈ B, g x y := by
      intro x
      rw [← sum_image (f := fun y => g x y) (fun y hy w hw h => injB hy hw h), image_eq hB injB]
    calc ∑ x ∈ A, ∑ y ∈ B, g (f x) (f y) = ∑ x ∈ A, ∑ y ∈ B, g (f x) y :=
          sum_congr rfl (fun x _ => h1 (f x))
      _ = ∑ x ∈ A, ∑ y ∈ B, g x y := by
          rw [← sum_image (f := fun x => ∑ y ∈ B, g x y) (fun x hx w hw h => injA hx hw h),
            image_eq hA injA]
  have total : ∑ x ∈ A, ∑ y ∈ B, (g (3 * x + 1) (3 * y + 1) - g x y)
      = ∑ x ∈ A, ∑ y ∈ B, (((e x : ℤ) - e y) + g (f x) (f y) - g x y) :=
    sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => by rw [pair x hx y hy]))
  simp only [sum_sub_distrib, sum_add_distrib] at total
  rw [perm] at total
  have h3 : ∑ x ∈ A, ∑ y ∈ B, ((e x : ℤ) - e y)
      = ∑ x ∈ A, ((B.card : ℤ) * e x - ∑ y ∈ B, (e y : ℤ)) :=
    sum_congr rfl (fun x _ => by rw [sum_sub_distrib, sum_const, nsmul_eq_mul])
  have h4 : ∑ x ∈ A, ∑ y ∈ B, ((e x : ℤ) - e y)
      = (B.card : ℤ) * (∑ x ∈ A, e x : ℕ) - (A.card : ℤ) * (∑ y ∈ B, e y : ℕ) := by
    rw [h3, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    push_cast; ring
  simp only [sum_sub_distrib] at h4 ⊢
  linarith

/-- **Slope comparison.** With no reversed crossing, `S_B K_A ≤ S_A K_B`. -/
theorem slope_le {A B : Finset ℕ} {f e : ℕ → ℕ}
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ y ∈ B, f y ∈ B)
    (he : ∀ z ∈ A ∪ B, 3 * z + 1 = 2 ^ e z * f z)
    (injA : Set.InjOn f A) (injB : Set.InjOn f B)
    (hcross : ∀ x ∈ A, ∀ y ∈ B, g x y ≤ g (3 * x + 1) (3 * y + 1)) :
    (∑ y ∈ B, e y) * A.card ≤ (∑ x ∈ A, e x) * B.card := by
  have h := slope_identity hA hB he injA injB
  have hnn : 0 ≤ ∑ x ∈ A, ∑ y ∈ B, (g (3 * x + 1) (3 * y + 1) - g x y) :=
    sum_nonneg (fun x hx => sum_nonneg (fun y hy => by linarith [hcross x hx y hy]))
  have : ((∑ y ∈ B, e y) * A.card : ℕ) ≤ ((∑ x ∈ A, e x) * B.card : ℕ) := by
    have h' : ((∑ y ∈ B, e y : ℕ) : ℤ) * A.card ≤ ((∑ x ∈ A, e x : ℕ) : ℤ) * B.card := by
      linarith
    exact_mod_cast h'
  exact this

end CollatzConjecture.NinefoldIdentity
