import Mathlib

/-!
# Spread of a set in one residue class

If `K` naturals lie in `[x0, P]` (with `x0` among them) and are pairwise congruent modulo
`q > 0`, then `(K - 1) q ≤ P - x0`. For a cycle whose odd states lie in one class modulo `2g`
with peak `P < 24 m` this gives `2g (K-1) < 23 m` (Rossi n-981bf06d26 §2: `m > 6(K-1)/23`
already for `g ≥ 3`, used to bound `Λ`).
-/

namespace CollatzConjecture.ResidueClassSpread

open Finset

theorem card_spread {A : Finset ℕ} {q x0 P : ℕ} (hq : 0 < q)
    (hmod : ∀ x ∈ A, x % q = x0 % q) (hx0 : x0 ∈ A) (hlo : ∀ x ∈ A, x0 ≤ x)
    (hhi : ∀ x ∈ A, x ≤ P) :
    (A.card - 1) * q ≤ P - x0 := by
  have hrep : ∀ x ∈ A, x = x0 + q * ((x - x0) / q) := by
    intro x hx
    have h0 : (x - x0) % q = 0 := Nat.sub_mod_eq_zero_of_mod_eq (hmod x hx)
    have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)
    have := hlo x hx
    rw [mul_comm]; omega
  have hinj : Set.InjOn (fun x => (x - x0) / q) A := by
    intro x hx y hy h
    simp only at h
    rw [hrep x hx, hrep y hy, h]
  have hsub : A.image (fun x => (x - x0) / q) ⊆ range ((P - x0) / q + 1) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by have := hhi x hx; omega)
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at hc
  calc (A.card - 1) * q ≤ ((P - x0) / q) * q := Nat.mul_le_mul_right _ (Nat.sub_le_of_le_add hc)
    _ ≤ P - x0 := Nat.div_mul_le_self _ _

end CollatzConjecture.ResidueClassSpread
