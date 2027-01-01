import Collatz.Ledger.MixedResiduesMore

/-!
Guarded B15, 4649 via 3885 (n-a1c86c5137): straight contact at clocks 51/50.
For `B = 47455441246790905618 + 132966527198300209152 j` and
`C = 7909240207798483858 + 22161087866383368192 j`, the ordered arm pairs are
`(T^[51] B, T^[51] (9B-1)) = (T^[50] C, T^[50] (9C-1))
  = (5952046977434339 + 3^34 j, 17856140932303013 + 3^35 j)`.

Slopes `2^51 · 3^10` (B) and `2^50 · 3^9` (C); by `shortcutIterate_add_pow` the
arm gains are `3^24·3^10 = 3^25·3^9 = 3^34` and `3^23·3^12 = 3^24·3^11 = 3^35`.
-/

namespace CollatzConjecture.B15Pair3885Contacts

open CollatzConjecture

theorem nine_sub (A X : ℕ) (hA : 1 ≤ A) (c : ℕ) :
    9 * (A + 2 ^ c * X) - 1 = (9 * A - 1) + 2 ^ c * (9 * X) := by
  rw [show 2 ^ c * (9 * X) = 9 * (2 ^ c * X) by ring]
  generalize 2 ^ c * X = Y
  omega

theorem B_eq (j : ℕ) :
    47455441246790905618 + 132966527198300209152 * j =
      47455441246790905618 + 2 ^ 51 * (3 ^ 10 * j) := by ring
theorem C_eq (j : ℕ) :
    7909240207798483858 + 22161087866383368192 * j =
      7909240207798483858 + 2 ^ 50 * (3 ^ 9 * j) := by ring

theorem bB : shortcutStep^[51] 47455441246790905618 = 5952046977434339 := by decide +kernel
theorem b9B : shortcutStep^[51] (9 * 47455441246790905618 - 1) = 17856140932303013 := by
  decide +kernel
theorem bC : shortcutStep^[50] 7909240207798483858 = 5952046977434339 := by decide +kernel
theorem b9C : shortcutStep^[50] (9 * 7909240207798483858 - 1) = 17856140932303013 := by
  decide +kernel
theorem sB : shortcutSlope 51 47455441246790905618 = 3 ^ 24 := by decide +kernel
theorem s9B : shortcutSlope 51 (9 * 47455441246790905618 - 1) = 3 ^ 23 := by decide +kernel
theorem sC : shortcutSlope 50 7909240207798483858 = 3 ^ 25 := by decide +kernel
theorem s9C : shortcutSlope 50 (9 * 7909240207798483858 - 1) = 3 ^ 24 := by decide +kernel

theorem armB (j : ℕ) :
    shortcutStep^[51] (47455441246790905618 + 132966527198300209152 * j) =
      5952046977434339 + 3 ^ 34 * j := by
  rw [B_eq, shortcutIterate_add_pow, bB, sB]; ring

theorem arm9B (j : ℕ) :
    shortcutStep^[51] (9 * (47455441246790905618 + 132966527198300209152 * j) - 1) =
      17856140932303013 + 3 ^ 35 * j := by
  rw [B_eq, nine_sub _ _ (by norm_num), shortcutIterate_add_pow, b9B, s9B]; ring

theorem armC (j : ℕ) :
    shortcutStep^[50] (7909240207798483858 + 22161087866383368192 * j) =
      5952046977434339 + 3 ^ 34 * j := by
  rw [C_eq, shortcutIterate_add_pow, bC, sC]; ring

theorem arm9C (j : ℕ) :
    shortcutStep^[50] (9 * (7909240207798483858 + 22161087866383368192 * j) - 1) =
      17856140932303013 + 3 ^ 35 * j := by
  rw [C_eq, nine_sub _ _ (by norm_num), shortcutIterate_add_pow, b9C, s9C]; ring

/-- The ordered arm pairs coincide (straight contact). -/
theorem straight (j : ℕ) :
    shortcutStep^[51] (47455441246790905618 + 132966527198300209152 * j) =
        shortcutStep^[50] (7909240207798483858 + 22161087866383368192 * j) ∧
      shortcutStep^[51] (9 * (47455441246790905618 + 132966527198300209152 * j) - 1) =
        shortcutStep^[50] (9 * (7909240207798483858 + 22161087866383368192 * j) - 1) :=
  ⟨(armB j).trans (armC j).symm, (arm9B j).trans (arm9C j).symm⟩

end CollatzConjecture.B15Pair3885Contacts
