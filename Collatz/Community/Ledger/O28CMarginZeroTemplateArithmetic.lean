import Mathlib

/-!
# o28 C-margin-0 template row: the finite arithmetic (note n-5a32afe431)

Kernel-checked finite facts for the first `C(1,11)` receiver template row:
the parity word (38 letters, 28 `O`, 10 `E`), `8528977743364 ≡ 1 (mod 3^11)`,
`v₃(2^44 + C) = 11` for `C = −388123077883` (stated as `3^11 ∣ x`, `x % 3^12 = 354294 ≠ 0`,
with the explicit cofactor `97117439 ≡ 2 mod 3`), the census sum and `3^28`.
Bridge, safety, guard and tail are not claimed here.
-/

namespace CollatzConjecture.O28CMarginZeroTemplateArithmetic

/-- The template parity word. -/
def word : List Char :=
  ['O', 'E', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O',
    'E', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'O', 'E', 'E', 'E', 'E', 'E', 'O', 'E', 'E', 'O',
    'E', 'O']

theorem word_facts :
    word.length = 38 ∧ word.count 'O' = 28 ∧ word.count 'E' = 10 ∧
      word.all (fun c => c = 'O' ∨ c = 'E') = true := by
  decide

theorem residue_one : 8528977743364 % 177147 = 1 ∧ (177147 : ℕ) = 3 ^ 11 := by
  norm_num

/-- The template constant `C`. -/
def C : ℤ := -388123077883

theorem v3_eq_eleven :
    (2 : ℤ) ^ 44 + C = 3 ^ 11 * 97117439 ∧ 97117439 % 3 = 2 ∧
      (3 : ℤ) ^ 11 ∣ 2 ^ 44 + C ∧ ((2 : ℤ) ^ 44 + C) % 3 ^ 12 = 354294 ∧
      ¬ (3 : ℤ) ^ 12 ∣ 2 ^ 44 + C := by
  unfold C
  refine ⟨by norm_num, by norm_num, ⟨97117439, by norm_num⟩, by norm_num, ?_⟩
  rw [Int.dvd_iff_emod_eq_zero]
  norm_num

theorem sums : 77688 + 94896 + 563519 = 736103 ∧ (3 : ℕ) ^ 28 = 22876792454961 := by
  norm_num

end CollatzConjecture.O28CMarginZeroTemplateArithmetic
