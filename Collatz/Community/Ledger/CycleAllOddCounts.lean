import Mathlib
import Collatz.Community.Ledger.CycleModThreeCount

/-!
# All halving counts odd ⇒ all states `≡ -1 (mod 3)`

Rossi n-981bf06d26 §1: if every `e_i` is odd then every odd state is `≡ -1 (mod 3)`,
so `3 ∣ g = gcd (x_i - x_j)/2`. Conversely all states `≡ 2 (mod 3)` forces all `e` odd.
-/

namespace CollatzConjecture.CycleAllOddCounts

open Finset

theorem all_two_of_all_odd {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, e x % 2 = 1) : ∀ y ∈ A, y % 3 = 2 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CycleMaxResidue.exists_pred hA injA hy
  exact (CycleModThreeCount.image_mod_three (he x hx)).2 (hodd x hx)

theorem all_odd_of_all_two {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (h2 : ∀ y ∈ A, y % 3 = 2) : ∀ x ∈ A, e x % 2 = 1 := by
  intro x hx
  exact (CycleModThreeCount.image_mod_three (he x hx)).1 (h2 _ (hA x hx))

theorem three_dvd_diff {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, e x % 2 = 1) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    (3 : ℤ) ∣ (a : ℤ) - b := by
  have h1 := all_two_of_all_odd hA injA he hodd a ha
  have h2 := all_two_of_all_odd hA injA he hodd b hb
  omega

end CollatzConjecture.CycleAllOddCounts
