import Mathlib

/-!
# v2=9 Eligible licence arithmetic (n-4287776f81)

Licence identity `T^9 (9*(4402+4608n)-1) = 6268+6561n` for the
shortcut Collatz step, exact-verified symbolically (parity pattern
odd,even,odd,even,odd,even,even,odd,even), plus residue facts
`4402 % 288 = 82`, `9010 % 288 = 82`, `9010 % 4608 = 4402`.

Eligible/Safe/LowForm/Avoids predicate identification and both
row-314 callbacks are unproved inputs. Conditional interface.
-/

namespace CollatzConjecture.V29EligibleLicence

def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem licence_iterate (n : ℕ) :
    step^[9] (9 * (4402 + 4608 * n) - 1) = 6268 + 6561 * n := by
  have h1 : step (9 * (4402 + 4608 * n) - 1) = 59426 + 62208 * n := by
    unfold step; split_ifs <;> omega
  have h2 : step (59426 + 62208 * n) = 29713 + 31104 * n := by
    unfold step; split_ifs <;> omega
  have h3 : step (29713 + 31104 * n) = 44570 + 46656 * n := by
    unfold step; split_ifs <;> omega
  have h4 : step (44570 + 46656 * n) = 22285 + 23328 * n := by
    unfold step; split_ifs <;> omega
  have h5 : step (22285 + 23328 * n) = 33428 + 34992 * n := by
    unfold step; split_ifs <;> omega
  have h6 : step (33428 + 34992 * n) = 16714 + 17496 * n := by
    unfold step; split_ifs <;> omega
  have h7 : step (16714 + 17496 * n) = 8357 + 8748 * n := by
    unfold step; split_ifs <;> omega
  have h8 : step (8357 + 8748 * n) = 12536 + 13122 * n := by
    unfold step; split_ifs <;> omega
  have h9 : step (12536 + 13122 * n) = 6268 + 6561 * n := by
    unfold step; split_ifs <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem residues : 4402 % 288 = 82 ∧ 9010 % 288 = 82 ∧
    9010 % 4608 = 4402 ∧ 4402 < 2 ^ 30 ∧ 4608 < 2 ^ 30 := by
  norm_num

end CollatzConjecture.V29EligibleLicence
