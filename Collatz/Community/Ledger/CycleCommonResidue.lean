import Mathlib
import Collatz.Community.Ledger.NinefoldSlope

/-!
# A common residue of the odd states of a cycle

Rossi n-981bf06d26 §2: if all odd states of a cycle lie in one class modulo `g` and some state
has halving count `1` (for example the minimum), then every state is `≡ -1 (mod g)` and every
halving count has `2^e ≡ 2 (mod g)`; if moreover `4 ∣ g`, every halving count is `1`.
Also (§1): if every halving count is odd, every odd state is `≡ -1 (mod 3)`.
-/

namespace CollatzConjecture.CycleCommonResidue

open Finset

theorem residue_neg_one {A : Finset ℕ} {f e : ℕ → ℕ} {g c : ℤ} {m : ℕ}
    (hA : ∀ x ∈ A, f x ∈ A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hc : ∀ x ∈ A, g ∣ (x : ℤ) - c) (hm : m ∈ A) (hem : e m = 1) :
    ∀ x ∈ A, g ∣ (x : ℤ) + 1 ∧ g ∣ (2 : ℤ) ^ e x - 2 := by
  have h1 := he m hm
  rw [hem, pow_one] at h1
  have h1' : (3 * (m : ℤ) + 1) = 2 * (f m : ℤ) := by exact_mod_cast h1
  have hc1 : g ∣ c + 1 := by
    have := dvd_sub (dvd_mul_of_dvd_right (hc (f m) (hA m hm)) 2)
      (dvd_mul_of_dvd_right (hc m hm) 3)
    have e1 : (2 : ℤ) * ((f m : ℤ) - c) - 3 * ((m : ℤ) - c) = c + 1 := by linarith
    rwa [e1] at this
  have hx1 : ∀ x ∈ A, g ∣ (x : ℤ) + 1 := fun x hx => by
    have := dvd_add (hc x hx) hc1
    rwa [show (x : ℤ) - c + (c + 1) = x + 1 by ring] at this
  intro x hx
  refine ⟨hx1 x hx, ?_⟩
  have h2 : (3 * (x : ℤ) + 1) = 2 ^ e x * (f x : ℤ) := by exact_mod_cast he x hx
  have := dvd_sub (dvd_mul_of_dvd_right (hx1 (f x) (hA x hx)) ((2 : ℤ) ^ e x))
    (dvd_mul_of_dvd_right (hx1 x hx) 3)
  have e2 : (2 : ℤ) ^ e x * ((f x : ℤ) + 1) - 3 * ((x : ℤ) + 1) = 2 ^ e x - 2 := by
    linear_combination -h2
  rwa [e2] at this

/-- With `4 ∣ g`, every halving count is `1`. -/
theorem all_counts_one {A : Finset ℕ} {f e : ℕ → ℕ} {g c : ℤ} {m : ℕ}
    (hA : ∀ x ∈ A, f x ∈ A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1)
    (hc : ∀ x ∈ A, g ∣ (x : ℤ) - c) (hm : m ∈ A) (hem : e m = 1) (h4 : (4 : ℤ) ∣ g) :
    ∀ x ∈ A, e x = 1 := by
  intro x hx
  have h := dvd_trans h4 (residue_neg_one hA he hc hm hem x hx).1
  have hn : 4 ∣ x + 1 := by exact_mod_cast h
  have hfx := hodd (f x) (hA x hx)
  have hex := he x hx
  rcases Nat.lt_or_ge (e x) 2 with hlt | hge
  · interval_cases hk : e x
    · simp at hex; omega
    · rfl
  · exfalso
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
    rw [hk, pow_add] at hex
    have h4' : 4 ∣ 3 * x + 1 := ⟨2 ^ k * f x, by rw [hex]; ring⟩
    omega

theorem three_dvd_two_pow_add_one {k : ℕ} (hk : k % 2 = 1) : 3 ∣ 2 ^ k + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- **All halving counts odd ⇒ all odd states `≡ -1 (mod 3)`.** -/
theorem odd_counts_neg_one_mod_three {A : Finset ℕ} {f e : ℕ → ℕ}
    (hA : ∀ x ∈ A, f x ∈ A) (injA : Set.InjOn f A)
    (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x) (hoddc : ∀ x ∈ A, e x % 2 = 1) :
    ∀ x ∈ A, x % 3 = 2 := by
  intro x hx
  have himg := NinefoldSlope.image_eq hA injA
  rw [← himg] at hx
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  have h3 := three_dvd_two_pow_add_one (hoddc y hy)
  have hey := he y hy
  have hd : 3 ∣ 2 ^ e y * (f y + 1) := by
    have : 2 ^ e y * (f y + 1) = 3 * y + (2 ^ e y + 1) := by rw [mul_add, ← hey]; ring
    rw [this]
    exact dvd_add (dvd_mul_right 3 y) h3
  have hcop : Nat.Coprime 3 (2 ^ e y) := Nat.Coprime.pow_right _ (by norm_num)
  have := hcop.dvd_of_dvd_mul_left hd
  omega

end CollatzConjecture.CycleCommonResidue
