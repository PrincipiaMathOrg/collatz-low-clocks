import Mathlib
import Collatz.Community.Ledger.CycleMinCount

/-!
# A common residue modulo an odd `g` forces `g ∣ 2^(S-K) - 1`

From `CycleMinCount.odd_part_order` (each `g ∣ 2^(e x - 1) - 1`), multiplying over the cycle:
`g ∣ 2^(S - K) - 1`, i.e. `ord_g 2 ∣ S - K` (Rossi n-981bf06d26 §2, `R = (S-K)/d`).
-/

namespace CollatzConjecture.CycleOrderSum

open Finset

theorem dvd_pow_sum_sub_one {g : ℤ} {A : Finset ℕ} {k : ℕ → ℕ}
    (h : ∀ x ∈ A, g ∣ (2 : ℤ) ^ k x - 1) : g ∣ (2 : ℤ) ^ (∑ x ∈ A, k x) - 1 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, pow_add]
    have h1 := h a (mem_insert_self a s)
    have h2 := ih (fun x hx => h x (mem_insert_of_mem hx))
    have : (2 : ℤ) ^ k a * 2 ^ (∑ x ∈ s, k x) - 1
        = 2 ^ k a * (2 ^ (∑ x ∈ s, k x) - 1) + (2 ^ k a - 1) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) h1

theorem sum_sub_card {A : Finset ℕ} {e : ℕ → ℕ} (h : ∀ x ∈ A, 1 ≤ e x) :
    ∑ x ∈ A, (e x - 1) + A.card = ∑ x ∈ A, e x := by
  rw [card_eq_sum_ones, ← sum_add_distrib]
  exact sum_congr rfl (fun x hx => by have := h x hx; omega)

/-- **`g ∣ 2^(S-K) - 1`** for a nontrivial cycle whose odd states share a class modulo odd `g`. -/
theorem order_divides {A : Finset ℕ} {f e : ℕ → ℕ} {g c : ℤ}
    (hA : ∀ x ∈ A, f x ∈ A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hne : A.Nonempty) (h1 : ∀ x ∈ A, 1 < x)
    (hc : ∀ x ∈ A, g ∣ (x : ℤ) - c) (hg : Odd g) :
    A.card ≤ ∑ x ∈ A, e x ∧ g ∣ (2 : ℤ) ^ (∑ x ∈ A, e x - A.card) - 1 := by
  have hp := CycleMinCount.odd_part_order hA he hodd hne h1 hc hg
  have hs := sum_sub_card (fun x hx => (hp x hx).1)
  refine ⟨by omega, ?_⟩
  rw [show ∑ x ∈ A, e x - A.card = ∑ x ∈ A, (e x - 1) by omega]
  exact dvd_pow_sum_sub_one (fun x hx => (hp x hx).2)

end CollatzConjecture.CycleOrderSum
