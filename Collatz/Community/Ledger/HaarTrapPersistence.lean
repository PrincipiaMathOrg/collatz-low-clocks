import Mathlib

/-!
Haar branch bijection / beta trap persistence core
(part lean-1106edd0008b).

Exact conditional interface: a branch bijection preserves counting
measure of every set (the finite Haar/iid step); the trap value
`beta = 5 * 3^d - 1` satisfies `beta + 1 = 5 * 3^d`; and a per-step
survival factor of at least `4/5 = 0.8` iterates to persistence
`(4/5)^s`. Identification of the concrete branch map with the Collatz
parity process and the per-step survival bound are explicit hypotheses,
not proved here. Conditional interface only.
-/

namespace CollatzConjecture.HaarTrapPersistence

open Finset

/-- Branch bijection preserves counting measure: the image of a finset
under a bijection has the same cardinality. -/
theorem card_image_bijection {α β : Type*} [DecidableEq β] (e : α ≃ β)
    (s : Finset α) :
    (s.image e).card = s.card :=
  Finset.card_image_of_injective s e.injective

/-- Branch bijection preserves counting measure of preimages. -/
theorem card_preimage_bijection {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (t : Finset β) :
    (Finset.univ.filter (fun x => e x ∈ t)).card = t.card := by
  have h := Finset.card_image_of_injective
    (Finset.univ.filter (fun x => e x ∈ t)) e.injective
  have himg : (Finset.univ.filter (fun x => e x ∈ t)).image e = t := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨e.symm y, by simpa using hy, by simp⟩
  rw [himg] at h
  exact h.symm

/-- Trap value arithmetic: `beta d = 5 * 3^d - 1` satisfies
`beta d + 1 = 5 * 3^d`. -/
def beta (d : ℕ) : ℕ := 5 * 3 ^ d - 1

theorem beta_add_one (d : ℕ) : beta d + 1 = 5 * 3 ^ d := by
  unfold beta
  have h : 0 < 5 * 3 ^ d := by positivity
  omega

theorem beta_pos (d : ℕ) : 0 < beta d := by
  unfold beta
  have h : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
  omega

/-- `beta d ≡ 4 [MOD 5]` for every `d` (since `beta d + 1 = 5 * 3^d`). -/
theorem beta_mod_five (d : ℕ) : beta d % 5 = 4 := by
  have h := beta_add_one d
  omega

/-- Trap persistence: per-step survival at least `4/5` iterates to
`(4/5)^s` persistence of the initial mass. -/
theorem persistence_iterate (m : ℕ → ℝ) (hm : ∀ s, 0 ≤ m s)
    (hstep : ∀ s, (4 : ℝ) / 5 * m s ≤ m (s + 1)) :
    ∀ s, (4 / 5 : ℝ) ^ s * m 0 ≤ m s := by
  intro s
  induction s with
  | zero => simp
  | succ k ih =>
      calc (4 / 5 : ℝ) ^ (k + 1) * m 0
          = 4 / 5 * ((4 / 5 : ℝ) ^ k * m 0) := by ring
        _ ≤ 4 / 5 * m k :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ m (k + 1) := hstep k

/-- Persistence in the `0.8^s` form stated in the part goal. -/
theorem persistence_point_eight (m : ℕ → ℝ) (hm : ∀ s, 0 ≤ m s)
    (hstep : ∀ s, (0.8 : ℝ) * m s ≤ m (s + 1)) (s : ℕ) :
    (0.8 : ℝ) ^ s * m 0 ≤ m s := by
  have h48 : (0.8 : ℝ) = 4 / 5 := by norm_num
  rw [h48] at hstep ⊢
  exact persistence_iterate m hm hstep s

end CollatzConjecture.HaarTrapPersistence
