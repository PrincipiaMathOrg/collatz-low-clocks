import Mathlib.Tactic

/-!
# b2 = 2^(g1+g2) * b0 - 2^g2 - 3 arithmetic

Abstract conditional arithmetic only. No claim that `g1 + g2 <= 8`,
no finite-support or census-absence claim.
-/

namespace B2G2Arithmetic

/-- Two-step formula: from `b1 = 2^g1 * b0 - 1` and
`b2 = 2^g2 * b1 - 3` follows `b2 = 2^(g1+g2) * b0 - 2^g2 - 3`. -/
theorem b2_formula (b0 b1 b2 : ℤ) (g1 g2 : ℕ)
    (h1 : b1 = 2 ^ g1 * b0 - 1)
    (h2 : b2 = 2 ^ g2 * b1 - 3) :
    b2 = 2 ^ (g1 + g2) * b0 - 2 ^ g2 - 3 := by
  rw [h2, h1, pow_add]
  ring

/-- G2 = 9, b0 = 1, parity-allowed g1 in {1,3,5,7}:
b2 in {253, 445, 493, 505}. -/
theorem g2_nine_candidates (b1 b2 : ℤ) (g1 g2 : ℕ)
    (hg : g1 + g2 = 9)
    (hg1 : g1 ∈ ({1, 3, 5, 7} : Finset ℕ))
    (h1 : b1 = 2 ^ g1 * 1 - 1)
    (h2 : b2 = 2 ^ g2 * b1 - 3) :
    b2 ∈ ({253, 445, 493, 505} : Finset ℤ) := by
  have hf := b2_formula 1 b1 b2 g1 g2 h1 h2
  fin_cases hg1 <;> simp_all <;> omega

/-- G2 = 8, b0 = 1: words (g1,g2) = (1,7), (7,1), (5,3)
give b2 = 125, 251, 245 respectively. -/
theorem g2_eight_words (b1 b2 : ℤ) (g1 g2 : ℕ)
    (h1 : b1 = 2 ^ g1 * 1 - 1)
    (h2 : b2 = 2 ^ g2 * b1 - 3)
    (hw : (g1 = 1 ∧ g2 = 7) ∨ (g1 = 7 ∧ g2 = 1) ∨ (g1 = 5 ∧ g2 = 3)) :
    (g1 = 1 ∧ g2 = 7 ∧ b2 = 125) ∨
    (g1 = 7 ∧ g2 = 1 ∧ b2 = 251) ∨
    (g1 = 5 ∧ g2 = 3 ∧ b2 = 245) := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp_all <;> norm_num at h1 h2 ⊢ <;> omega

end B2G2Arithmetic
