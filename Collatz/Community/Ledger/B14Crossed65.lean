import Collatz.Ledger.MixedResiduesMore

/-!
Guarded B14 4683 crossed Floor donor contacts (n-3b66da253c).
For `u = 253612 + 531441 j`, `S = 6005673655858 + 84537841287168 u` and
`D = 70765903820025040690 + 27 · 2^65 · u`:
`T^[65] D = T^[32] (9S - 1)` and `T^[65] (9D - 1) = T^[32] S` for every `j`.

Slopes in `j`: `S` has `2^32 · 3^21`, `D` has `2^65 · 3^15`.  By
`shortcutIterate_add_pow` the four arms move by `3^19·3^15 = 3^11·3^23 = 3^34`
and `3^24·3^17 = 3^20·3^21 = 3^41`; the `j = 0` contacts are kernel checks.
-/

namespace CollatzConjecture.B14Crossed65

open CollatzConjecture

def S0 : ℕ := 21439817010194906674
def D0 : ℕ := 252629116299071667464638258

theorem base1 : shortcutStep^[65] D0 = shortcutStep^[32] (9 * S0 - 1) := by decide +kernel
theorem base2 : shortcutStep^[65] (9 * D0 - 1) = shortcutStep^[32] S0 := by decide +kernel
theorem sD : shortcutSlope 65 D0 = 3 ^ 19 := by decide +kernel
theorem s9S : shortcutSlope 32 (9 * S0 - 1) = 3 ^ 11 := by decide +kernel
theorem s9D : shortcutSlope 65 (9 * D0 - 1) = 3 ^ 24 := by decide +kernel
theorem sS : shortcutSlope 32 S0 = 3 ^ 20 := by decide +kernel

theorem S_eq (j : ℕ) :
    6005673655858 + 84537841287168 * (253612 + 531441 * j) = S0 + 2 ^ 32 * (3 ^ 21 * j) := by
  unfold S0; ring

theorem D_eq (j : ℕ) :
    70765903820025040690 + 27 * 2 ^ 65 * (253612 + 531441 * j) = D0 + 2 ^ 65 * (3 ^ 15 * j) := by
  unfold D0; ring

theorem nine_sub (A X : ℕ) (hA : 1 ≤ A) (c : ℕ) :
    9 * (A + 2 ^ c * X) - 1 = (9 * A - 1) + 2 ^ c * (9 * X) := by
  rw [show 2 ^ c * (9 * X) = 9 * (2 ^ c * X) by ring]
  generalize 2 ^ c * X = Y
  omega

/-- First crossed contact: `T^[65] D = T^[32] (9S - 1)`. -/
theorem contact1 (j : ℕ) :
    shortcutStep^[65] (70765903820025040690 + 27 * 2 ^ 65 * (253612 + 531441 * j)) =
      shortcutStep^[32] (9 * (6005673655858 + 84537841287168 * (253612 + 531441 * j)) - 1) := by
  rw [D_eq, S_eq, nine_sub _ _ (by unfold S0; norm_num), shortcutIterate_add_pow,
    shortcutIterate_add_pow, base1, sD, s9S]
  ring

/-- Second crossed contact: `T^[65] (9D - 1) = T^[32] S`. -/
theorem contact2 (j : ℕ) :
    shortcutStep^[65] (9 * (70765903820025040690 + 27 * 2 ^ 65 * (253612 + 531441 * j)) - 1) =
      shortcutStep^[32] (6005673655858 + 84537841287168 * (253612 + 531441 * j)) := by
  rw [D_eq, S_eq, nine_sub _ _ (by unfold D0; norm_num), shortcutIterate_add_pow,
    shortcutIterate_add_pow, base2, s9D, sS]
  ring

end CollatzConjecture.B14Crossed65
