import Collatz.Ledger.MixedResiduesMore

/-!
Guarded B15 1495, third test (n-1d1e22148a): crossed contact at clocks 40/52.
For `u = 908 + 1024 v`, `B = 6582034 + 18874368 (2964124 + 3359232 u)` and
`C = 34926795991954 + 39582418599936 u`:
`T^[40] B = T^[52] (9C-1) = 4934113483327969 + 3^33 v` and
`T^[40] (9B-1) = T^[52] C = 20304993758552 + 3^28 v`.

In `v`, `B = 57626215890317074 + 2^40 · 3^10 v` and `C = 35975762884733842 + 2^52 · 9 v`;
slopes `3^23, 3^16` (B arms) and `3^26, 3^29` (C arms).
-/

namespace CollatzConjecture.B15Guarded1495Contact

open CollatzConjecture

theorem nine_sub (A X : ℕ) (hA : 1 ≤ A) (c : ℕ) :
    9 * (A + 2 ^ c * X) - 1 = (9 * A - 1) + 2 ^ c * (9 * X) := by
  rw [show 2 ^ c * (9 * X) = 9 * (2 ^ c * X) by ring]
  generalize 2 ^ c * X = Y
  omega

/-- `B` on the progression `u = 908 + 1024 v`. -/
def B (v : ℕ) : ℕ := 6582034 + 18874368 * (2964124 + 3359232 * (908 + 1024 * v))
/-- `C` on the progression `u = 908 + 1024 v`. -/
def C (v : ℕ) : ℕ := 34926795991954 + 39582418599936 * (908 + 1024 * v)

theorem B_eq (v : ℕ) : B v = 57626215890317074 + 2 ^ 40 * (3 ^ 10 * v) := by
  unfold B; ring
theorem C_eq (v : ℕ) : C v = 35975762884733842 + 2 ^ 52 * (9 * v) := by
  unfold C; ring

theorem bB : shortcutStep^[40] 57626215890317074 = 4934113483327969 := by decide +kernel
theorem b9B : shortcutStep^[40] (9 * 57626215890317074 - 1) = 20304993758552 := by
  decide +kernel
theorem bC : shortcutStep^[52] 35975762884733842 = 20304993758552 := by decide +kernel
theorem b9C : shortcutStep^[52] (9 * 35975762884733842 - 1) = 4934113483327969 := by
  decide +kernel
theorem sB : shortcutSlope 40 57626215890317074 = 3 ^ 23 := by decide +kernel
theorem s9B : shortcutSlope 40 (9 * 57626215890317074 - 1) = 3 ^ 16 := by decide +kernel
theorem sC : shortcutSlope 52 35975762884733842 = 3 ^ 26 := by decide +kernel
theorem s9C : shortcutSlope 52 (9 * 35975762884733842 - 1) = 3 ^ 29 := by decide +kernel

theorem armB (v : ℕ) : shortcutStep^[40] (B v) = 4934113483327969 + 3 ^ 33 * v := by
  rw [B_eq, shortcutIterate_add_pow, bB, sB]; ring

theorem arm9B (v : ℕ) : shortcutStep^[40] (9 * B v - 1) = 20304993758552 + 3 ^ 28 * v := by
  rw [B_eq, nine_sub _ _ (by norm_num), shortcutIterate_add_pow, b9B, s9B]; ring

theorem armC (v : ℕ) : shortcutStep^[52] (C v) = 20304993758552 + 3 ^ 28 * v := by
  rw [C_eq, shortcutIterate_add_pow, bC, sC]; ring

theorem arm9C (v : ℕ) : shortcutStep^[52] (9 * C v - 1) = 4934113483327969 + 3 ^ 33 * v := by
  rw [C_eq, nine_sub _ _ (by norm_num), shortcutIterate_add_pow, b9C, s9C]; ring

/-- Crossed contact: `T^[40] B = T^[52] (9C-1)` and `T^[40] (9B-1) = T^[52] C`. -/
theorem crossed (v : ℕ) :
    shortcutStep^[40] (B v) = shortcutStep^[52] (9 * C v - 1) ∧
      shortcutStep^[40] (9 * B v - 1) = shortcutStep^[52] (C v) :=
  ⟨(armB v).trans (arm9C v).symm, (arm9B v).trans (armC v).symm⟩

end CollatzConjecture.B15Guarded1495Contact
