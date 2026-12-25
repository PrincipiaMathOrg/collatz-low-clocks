import Mathlib
import Collatz.Community.Ledger.CycleExtremeResidues

/-!
# The maximum of a cycle is `≡ 5 (mod 12)`; its predecessor is `≡ 3 (mod 8)`

Let `f` map the finite set `A` of odd naturals injectively into itself with
`3x+1 = 2^(e x) f x`, and let `P > 1` be the maximum. Its predecessor `p` (`f p = P`) has
`e p = 1` (otherwise `P < p`), so `2P = 3p+1`: `P ≡ 2 (mod 3)`; with `P ≡ 1 (mod 4)`
(`CycleExtremeResidues.max_mod_four`) this is `P ≡ 5 (mod 12)`, and `p ≡ 3 (mod 8)`.
-/

namespace CollatzConjecture.CycleMaxResidue

open Finset

theorem exists_pred {A : Finset ℕ} {f : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) {y : ℕ} (hy : y ∈ A) : ∃ x ∈ A, f x = y := by
  have himg : A.image f = A := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact hA x hx
    · rw [card_image_of_injOn injA]
  rw [← himg] at hy
  obtain ⟨x, hx, h⟩ := mem_image.1 hy
  exact ⟨x, hx, h⟩

theorem pred_max {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) {P : ℕ} (hP : P ∈ A) (hmax : ∀ x ∈ A, x ≤ P)
    (hP1 : 1 < P) :
    ∃ p ∈ A, f p = P ∧ 2 * P = 3 * p + 1 := by
  obtain ⟨p, hp, hfp⟩ := exists_pred hA injA hP
  refine ⟨p, hp, hfp, ?_⟩
  have h := he p hp
  rw [hfp] at h
  have hpP := hmax p hp
  have hpo := hodd p hp
  have hPo := hodd P hP
  rcases Nat.lt_or_ge (e p) 2 with h2 | h2
  · interval_cases (e p)
    · simp at h; omega
    · rw [pow_one] at h; omega
  · exfalso
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
    rw [hk, pow_add] at h
    have : 4 * P ≤ 2 ^ 2 * 2 ^ k * P := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      nlinarith
    omega

theorem max_mod_twelve {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) {P : ℕ} (hP : P ∈ A) (hmax : ∀ x ∈ A, x ≤ P)
    (hP1 : 1 < P) :
    P % 12 = 5 := by
  obtain ⟨p, _, _, h2⟩ := pred_max hA injA he hodd hP hmax hP1
  have h4 := CycleExtremeResidues.max_mod_four hA he hodd hP hmax
  omega

theorem pred_mod_eight {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) {P : ℕ} (hP : P ∈ A) (hmax : ∀ x ∈ A, x ≤ P)
    (hP1 : 1 < P) :
    ∃ p ∈ A, f p = P ∧ p % 8 = 3 := by
  obtain ⟨p, hp, hfp, h2⟩ := pred_max hA injA he hodd hP hmax hP1
  have h4 := CycleExtremeResidues.max_mod_four hA he hodd hP hmax
  exact ⟨p, hp, hfp, by omega⟩

end CollatzConjecture.CycleMaxResidue
