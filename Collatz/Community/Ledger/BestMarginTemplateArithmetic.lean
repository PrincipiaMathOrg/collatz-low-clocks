import Mathlib

/-!
# Best-margin −2 template: the finite arithmetic (note n-c2fff223e7)

Kernel-checked finite facts for the best-margin −2 template row:
the parity word (35 letters, head `OE`, 26 `O`, 9 `E`), `2^41 < 3^26`,
the 3-adic valuation `v₃(2^41 + C) = 9` for `C = −26327444963` (stated as `3^9 ∣ x`,
`¬ 3^10 ∣ x`, with the explicit cofactor `110384383 ≡ 1 mod 3`), and the two census sums.
Margin-formula reconciliation, the residue = k identification and the census replay are not
claimed here.
-/

namespace CollatzConjecture.BestMarginTemplateArithmetic

/-- The template parity word. -/
def word : List Char :=
  ['O', 'E', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'E', 'O',
    'E', 'E', 'O', 'O', 'O', 'O', 'E', 'O', 'E', 'O', 'O', 'E', 'O', 'O', 'O', 'E', 'E']

theorem word_facts :
    word.length = 35 ∧ word.take 2 = ['O', 'E'] ∧ word.count 'O' = 26 ∧ word.count 'E' = 9 ∧
      word.all (fun c => c = 'O' ∨ c = 'E') = true := by
  decide

theorem pow_lt : (2 : ℕ) ^ 41 = 2199023255552 ∧ (3 : ℕ) ^ 26 = 2541865828329 ∧
    (2 : ℕ) ^ 41 < 3 ^ 26 := by
  norm_num

/-- The template constant `C`. -/
def C : ℤ := -26327444963

theorem v3_eq_nine :
    (2 : ℤ) ^ 41 + C = 3 ^ 9 * 110384383 ∧ 110384383 % 3 = 1 ∧
      (3 : ℤ) ^ 9 ∣ 2 ^ 41 + C ∧ ((2 : ℤ) ^ 41 + C) % 3 ^ 10 = 19683 ∧
      ¬ (3 : ℤ) ^ 10 ∣ 2 ^ 41 + C := by
  unfold C
  refine ⟨by norm_num, by norm_num, ⟨110384383, by norm_num⟩, by norm_num, ?_⟩
  rw [Int.dvd_iff_emod_eq_zero]
  norm_num

theorem sums :
    68293 + 131545 + 21006 + 504 + 418 + 378 + 340 + 1878 + 32 + 2 = 224396 ∧
      223219 + 804 + 373 = 224396 ∧ 19684 - 1 = 3 ^ 9 := by
  norm_num

end CollatzConjecture.BestMarginTemplateArithmetic
