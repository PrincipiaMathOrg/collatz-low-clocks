import Mathlib

/-!
# The `G_σ` expansion for gap lists (n-bcff68cb46)

For a gap list `g₁ … g_s` and a half `h` (`2h = 1`) in a commutative ring, put
`G [] = 0`, `G (g :: rest) = h^(1+g) (1 + 3 G rest)`.
* `G_closed`: `G l = ∑_{i<s} 3^i h^(1 + i + (g₁+…+g_{i+1}))`, the expansion
  `∑ 3^i 2^(-1-i-(g₁+…+g_{i+1}))` of the note.
* `G_cons`: the recursion `G = 2^(-1-g₁)(1 + 3 G_rest)` (by definition).
* `G_mod_three`: under any ring map to a ring where `3 = 0` sending `h ↦ -1`,
  `G (g :: rest) ↦ (-1)^(1+g)`.
* `half_mul_two`, `G_zmod_mod_three`: the instance `R = ZMod (3^s)` with `h = 2⁻¹`,
  reduced to `ZMod 3`.
The gap-list count bound `binom(s+j, j) ≤ 2.8396^s` is not formalized here.
-/

namespace GapListGExpansion

open Finset

variable {R : Type*} [CommRing R]

/-- `G h l`, recursively. -/
def G (h : R) : List ℕ → R
  | [] => 0
  | g :: rest => h ^ (1 + g) * (1 + 3 * G h rest)

theorem G_cons (h : R) (g : ℕ) (rest : List ℕ) :
    G h (g :: rest) = h ^ (1 + g) * (1 + 3 * G h rest) := rfl

theorem G_closed (h : R) (l : List ℕ) :
    G h l = ∑ i ∈ range l.length, 3 ^ i * h ^ (1 + i + (l.take (i + 1)).sum) := by
  induction l with
  | nil => simp [G]
  | cons g rest ih =>
    rw [G_cons, ih, List.length_cons, Finset.sum_range_succ', mul_add, Finset.mul_sum,
      Finset.mul_sum, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [List.take_succ_cons, List.sum_cons]
      ring
    · simp

theorem G_mod_three {S : Type*} [CommRing S] (φ : R →+* S) (h3 : (3 : S) = 0) (h : R)
    (hφ : φ h = -1) (g : ℕ) (rest : List ℕ) :
    φ (G h (g :: rest)) = (-1) ^ (1 + g) := by
  rw [G_cons, map_mul, map_pow, hφ, map_add, map_mul, map_one, map_ofNat, h3]
  ring

theorem half_mul_two (s : ℕ) : (2 : ZMod (3 ^ s)) * (2 : ZMod (3 ^ s))⁻¹ = 1 := by
  have hc : Nat.Coprime 2 (3 ^ s) := Nat.Coprime.pow_right s (by decide)
  exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hc

theorem G_zmod_mod_three (s : ℕ) (hs : s ≠ 0) (g : ℕ) (rest : List ℕ) :
    ZMod.castHom (dvd_pow_self 3 hs) (ZMod 3) (G (2 : ZMod (3 ^ s))⁻¹ (g :: rest))
      = (-1) ^ (1 + g) := by
  apply G_mod_three _ (by decide)
  have h1 := congrArg (ZMod.castHom (dvd_pow_self 3 hs) (ZMod 3)) (half_mul_two s)
  rw [map_mul, map_one, map_ofNat] at h1
  have key : ∀ x : ZMod 3, 2 * x = 1 → x = -1 := by decide
  exact key _ h1

end GapListGExpansion
