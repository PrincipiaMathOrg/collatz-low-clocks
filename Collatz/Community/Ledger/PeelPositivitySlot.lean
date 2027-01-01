import Mathlib

/-!
# Positivity-slot lemma for the peel chain `(1, 2, g₃)`

Abstract formalisation of the paper lemma in part `lean-a4ee54ced3f4`.
The chain is `bᵢ = 2 ^ gᵢ * bᵢ₋₁ - 3 ^ (i-1)` over the integers, with
`gᵢ ≥ 1` and every `bᵢ` positive (and, in the intended application, odd).
No census absence is claimed here: this file contains only the exact
algebraic positivity slots.
-/

namespace PeelPositivitySlot

/-- General positivity criterion for one peel step:
`b = 2 ^ g * bPrev - 3 ^ k` is positive iff `3 ^ k < 2 ^ g * bPrev`. -/
theorem pos_iff {b bPrev : ℤ} {g k : ℕ}
    (hb : b = 2 ^ g * bPrev - 3 ^ k) :
    0 < b ↔ 3 ^ k < 2 ^ g * bPrev := by
  rw [hb]
  constructor <;> intro h <;> linarith

/-- A peel slot is forced empty (non-positive) when the power term does
not exceed the subtracted power of three. -/
theorem nonpos_of_le {b bPrev : ℤ} {g k : ℕ}
    (hb : b = 2 ^ g * bPrev - 3 ^ k)
    (hle : 2 ^ g * bPrev ≤ 3 ^ k) :
    b ≤ 0 := by
  rw [hb]
  linarith

/-- Oddness is preserved by a peel step with `g ≥ 1`: an even multiple
of `bPrev` minus an odd power of three is odd. -/
theorem odd_step {b bPrev : ℤ} {g k : ℕ}
    (hb : b = 2 ^ g * bPrev - 3 ^ k) (hg : 1 ≤ g) :
    Odd b := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, g = m + 1 := ⟨g - 1, by omega⟩
  rw [hb, hm]
  have hodd : Odd ((3 : ℤ) ^ k) := Odd.pow (by norm_num)
  obtain ⟨t, ht⟩ := hodd
  refine ⟨2 ^ m * bPrev - t - 1, ?_⟩
  rw [ht]
  ring

/-- Part (1): from `b₀ = 1`, `g₁ = 1`, `g₂ = 2` one gets `b₁ = b₂ = 1`
and `b₃ = 2 ^ g₃ - 9`; positivity of `b₃` then forces `g₃ ≥ 4`. -/
theorem slot_one_two {b0 b1 b2 b3 : ℤ} {g1 g2 g3 : ℕ}
    (hb0 : b0 = 1) (hg1 : g1 = 1) (hg2 : g2 = 2)
    (h1 : b1 = 2 ^ g1 * b0 - 3 ^ 0)
    (h2 : b2 = 2 ^ g2 * b1 - 3 ^ 1)
    (h3 : b3 = 2 ^ g3 * b2 - 3 ^ 2)
    (hb3 : 0 < b3) :
    b1 = 1 ∧ b2 = 1 ∧ b3 = 2 ^ g3 - 9 ∧ 4 ≤ g3 := by
  subst hb0; subst hg1; subst hg2
  norm_num at h1
  rw [h1] at h2
  norm_num at h2
  rw [h2] at h3
  have hb3' : b3 = 2 ^ g3 - 9 := by rw [h3]; norm_num
  refine ⟨h1, h2, hb3', ?_⟩
  by_contra hlt
  push Not at hlt
  interval_cases g3 <;> norm_num [hb3'] at hb3

/-- Part (2): if moreover `g₃ = 4`, then `b₃ = 7` and
`b₄ = 2 ^ g₄ * 7 - 27`; positivity of `b₄` forces `g₄ ≥ 2`. -/
theorem slot_one_two_four {b3 b4 : ℤ} {g4 : ℕ}
    (hb3 : b3 = 2 ^ 4 - 9)
    (h4 : b4 = 2 ^ g4 * b3 - 3 ^ 3)
    (hb4 : 0 < b4) :
    b3 = 7 ∧ b4 = 2 ^ g4 * 7 - 27 ∧ 2 ≤ g4 := by
  have hb3' : b3 = 7 := by rw [hb3]; norm_num
  have hb4' : b4 = 2 ^ g4 * 7 - 27 := by rw [h4, hb3']; norm_num
  refine ⟨hb3', hb4', ?_⟩
  by_contra hlt
  push Not at hlt
  interval_cases g4 <;> norm_num [hb4'] at hb4

/-- Combined statement exactly as delegated: the `(1, 2, g₃)` slot
forces `g₃ ≥ 4`, and the `(1, 2, 4, g₄)` slot forces `g₄ ≥ 2`,
with all intermediate values pinned. -/
theorem peel_chain_one_two {b0 b1 b2 b3 b4 : ℤ} {g1 g2 g3 g4 : ℕ}
    (hb0 : b0 = 1) (hg1 : g1 = 1) (hg2 : g2 = 2)
    (h1 : b1 = 2 ^ g1 * b0 - 3 ^ 0)
    (h2 : b2 = 2 ^ g2 * b1 - 3 ^ 1)
    (h3 : b3 = 2 ^ g3 * b2 - 3 ^ 2)
    (h4 : b4 = 2 ^ g4 * b3 - 3 ^ 3)
    (hb3 : 0 < b3) (hb4 : 0 < b4) :
    b1 = 1 ∧ b2 = 1 ∧ b3 = 2 ^ g3 - 9 ∧ 4 ≤ g3 ∧
      (g3 = 4 → b3 = 7 ∧ b4 = 2 ^ g4 * 7 - 27 ∧ 2 ≤ g4) := by
  obtain ⟨hb1, hb2, hb3', hg3⟩ :=
    slot_one_two hb0 hg1 hg2 h1 h2 h3 hb3
  refine ⟨hb1, hb2, hb3', hg3, ?_⟩
  intro hg3eq
  have hb3'' : b3 = 2 ^ 4 - 9 := by rw [hb3', hg3eq]
  exact slot_one_two_four hb3'' h4 hb4

end PeelPositivitySlot
