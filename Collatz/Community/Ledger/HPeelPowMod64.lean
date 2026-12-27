import Mathlib
import Collatz.Community.Ledger.HPeelBMod32
import Collatz.Community.Ledger.HPeelMod64

/- Pow-three mod-64 companion (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPowMod64

theorem pow_three_sixteen_mul_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m)) % 64 = 1 := by
  have h : 3 ^ 16 ≡ 1 [MOD 64] := by decide
  have h2 := h.pow m
  rw [← pow_mul] at h2
  simpa [Nat.ModEq] using h2

theorem pow_three_sixteen_mul_add_one_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 1)) % 64 = 3 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 1 ≡ 3 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_two_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 2)) % 64 = 9 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 2 ≡ 9 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_three_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 3)) % 64 = 27 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 3 ≡ 27 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_four_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 4)) % 64 = 17 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 4 ≡ 17 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_five_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 5)) % 64 = 51 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 5 ≡ 51 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_six_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 6)) % 64 = 25 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 6 ≡ 25 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_seven_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 7)) % 64 = 11 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 7 ≡ 11 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_eight_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 8)) % 64 = 33 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 8 ≡ 33 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_nine_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 9)) % 64 = 35 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 9 ≡ 35 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_ten_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 10)) % 64 = 41 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 10 ≡ 41 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_eleven_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 11)) % 64 = 59 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 11 ≡ 59 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_twelve_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 12)) % 64 = 49 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 12 ≡ 49 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_thirteen_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 13)) % 64 = 19 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 13 ≡ 19 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_fourteen_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 14)) % 64 = 57 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 14 ≡ 57 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixteen_mul_add_fifteen_mod_sixty_four (m : ℕ) :
    (3 ^ (16 * m + 15)) % 64 = 43 := by
  have h1 : 3 ^ (16 * m) ≡ 1 [MOD 64] := by
    have hb := pow_three_sixteen_mul_mod_sixty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 15 ≡ 43 [MOD 64] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

end Collatz.Community.Ledger.HPeelPowMod64
