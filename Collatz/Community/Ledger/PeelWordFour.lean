import Mathlib

/-!
# Peel-chain closed forms for the word-4 families `(1,1,1,1)` and `(2,1,1,1)`

Abstract formalisation of part `lean-95d3c3561cb6`.  The chain is
`bᵢ = 2 ^ gᵢ * bᵢ₋₁ - 3 ^ (i-1)` over the integers.
No census absence is claimed: this file contains only exact algebra.

Correction to the delegated clause (3): `b₁ = (b₀ + 1) / 2 ^ g₁` does not
follow from the recurrence `b₁ = 2 ^ g₁ * b₀ - 1`.  Only the corrected
first-step oddness and mod-3 dichotomy are formalised below.
-/

namespace PeelWordFour

/-- Word `(1,1,1,1)` closed forms. -/
theorem word_one_one_one_one {b0 b1 b2 b3 b4 : ℤ}
    (h1 : b1 = 2 ^ 1 * b0 - 3 ^ 0)
    (h2 : b2 = 2 ^ 1 * b1 - 3 ^ 1)
    (h3 : b3 = 2 ^ 1 * b2 - 3 ^ 2)
    (h4 : b4 = 2 ^ 1 * b3 - 3 ^ 3) :
    b1 = 2 * b0 - 1 ∧ b2 = 4 * b0 - 5 ∧
      b3 = 8 * b0 - 19 ∧ b4 = 16 * b0 - 65 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Word `(2,1,1,1)` closed forms. -/
theorem word_two_one_one_one {b0 b1 b2 b3 b4 : ℤ}
    (h1 : b1 = 2 ^ 2 * b0 - 3 ^ 0)
    (h2 : b2 = 2 ^ 1 * b1 - 3 ^ 1)
    (h3 : b3 = 2 ^ 1 * b2 - 3 ^ 2)
    (h4 : b4 = 2 ^ 1 * b3 - 3 ^ 3) :
    b1 = 4 * b0 - 1 ∧ b2 = 8 * b0 - 5 ∧
      b3 = 16 * b0 - 19 ∧ b4 = 32 * b0 - 65 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- For odd `b0`, positivity of the `(1,1,1,1)` endpoint
`16 * b0 - 65` is equivalent to `b0 ≥ 5`. -/
theorem word1111_pos_iff {b0 : ℤ} (hb0 : Odd b0) :
    0 < 16 * b0 - 65 ↔ 5 ≤ b0 := by
  obtain ⟨k, hk⟩ := hb0
  constructor <;> intro h <;> omega

/-- Delegated numeric checks for the two families. -/
theorem examples :
    (2 * 175 - 1 = 349 ∧ 4 * 175 - 5 = 695 ∧
      8 * 175 - 19 = 1381 ∧ 16 * 175 - 65 = 2735) ∧
    (4 * 35 - 1 = 139 ∧ 8 * 35 - 5 = 275 ∧
      16 * 35 - 19 = 541 ∧ 32 * 35 - 65 = 1055) ∧
    (4 * 101 - 1 = 403 ∧ 8 * 101 - 5 = 803 ∧
      16 * 101 - 19 = 1597 ∧ 32 * 101 - 65 = 3167) := by
  norm_num

/-- Corrected first-step algebra: with `g ≥ 1`, `b1 = 2 ^ g * b0 - 1`
is odd. -/
theorem first_step_odd {b0 b1 : ℤ} {g : ℕ}
    (h1 : b1 = 2 ^ g * b0 - 3 ^ 0) (hg : 1 ≤ g) :
    Odd b1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, g = m + 1 := ⟨g - 1, by omega⟩
  rw [h1, hm]
  refine ⟨2 ^ m * b0 - 1, ?_⟩
  ring

/-- Corrected mod-3 dichotomy: if `b0 ≡ 2 [ZMOD 3]` then
`b1 = 2 ^ g * b0 - 1` is divisible by `3` when `g` is odd, and
`b1 ≡ 1 [ZMOD 3]` when `g` is even.  In particular `3 ∤ b1`
forces `g` even; no census statement is claimed. -/
theorem first_step_mod_three {b0 b1 : ℤ} {g : ℕ}
    (h1 : b1 = 2 ^ g * b0 - 3 ^ 0)
    (hb0 : b0 % 3 = 2) :
    (Odd g → b1 % 3 = 0) ∧ (Even g → b1 % 3 = 1) := by
  have h4 : ∀ k : ℕ, (4 : ℤ) ^ k % 3 = 1 := by
    intro k
    have h := Int.ModEq.pow k (by norm_num : (4 : ℤ) ≡ 1 [ZMOD 3])
    simp only [Int.ModEq, one_pow] at h
    omega
  have hpow : (2 : ℤ) ^ g % 3 = if Even g then 1 else 2 := by
    rcases Nat.even_or_odd g with he | ho
    · have he' := he
      obtain ⟨k, hk⟩ := he
      rw [if_pos he', hk]
      have h2 : (2 : ℤ) ^ (k + k) = 4 ^ k := by
        rw [show k + k = 2 * k by omega, pow_mul]
        norm_num
      rw [h2]
      exact h4 k
    · have ho' := ho
      obtain ⟨k, hk⟩ := ho
      rw [if_neg (by simpa using ho'), hk]
      have h2 : (2 : ℤ) ^ (2 * k + 1) = 2 * 4 ^ k := by
        rw [pow_succ, pow_mul]
        norm_num
        ring
      rw [h2]
      have := h4 k
      omega
  have h1' : b1 = 2 ^ g * b0 - 1 := by simpa using h1
  have hb0' : b0 ≡ 2 [ZMOD 3] := by
    simp only [Int.ModEq]
    omega
  constructor
  · intro ho
    have hne : ¬ Even g := by simpa using ho
    rw [if_neg hne] at hpow
    have hp : (2 : ℤ) ^ g ≡ 2 [ZMOD 3] := by
      simp only [Int.ModEq]
      omega
    have h := (hp.mul hb0').sub_right 1
    rw [← h1'] at h
    simp only [Int.ModEq] at h
    omega
  · intro he
    rw [if_pos he] at hpow
    have hp : (2 : ℤ) ^ g ≡ 1 [ZMOD 3] := by
      simp only [Int.ModEq]
      omega
    have h := (hp.mul hb0').sub_right 1
    rw [← h1'] at h
    simp only [Int.ModEq] at h
    omega

end PeelWordFour
