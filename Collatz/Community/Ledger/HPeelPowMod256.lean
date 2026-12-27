import Mathlib
import Collatz.Community.Ledger.HPeelBMod128
import Collatz.Community.Ledger.HPeelMod256

/- HPeelPowMod256 companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPowMod256

theorem pow_three_sixty_four_mul_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m)) % 256 = 1 := by
  have h : 3 ^ 64 ≡ 1 [MOD 256] := by decide
  have h2 := h.pow m
  rw [← pow_mul] at h2
  simpa [Nat.ModEq] using h2

theorem pow_three_sixty_four_mul_add_1_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 1)) % 256 = 3 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 1 ≡ 3 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_2_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 2)) % 256 = 9 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 2 ≡ 9 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_3_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 3)) % 256 = 27 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 3 ≡ 27 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_4_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 4)) % 256 = 81 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 4 ≡ 81 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_5_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 5)) % 256 = 243 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 5 ≡ 243 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_6_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 6)) % 256 = 217 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 6 ≡ 217 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_7_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 7)) % 256 = 139 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 7 ≡ 139 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_8_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 8)) % 256 = 161 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 8 ≡ 161 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_9_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 9)) % 256 = 227 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 9 ≡ 227 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_10_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 10)) % 256 = 169 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 10 ≡ 169 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_11_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 11)) % 256 = 251 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 11 ≡ 251 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_12_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 12)) % 256 = 241 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 12 ≡ 241 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_13_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 13)) % 256 = 211 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 13 ≡ 211 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_14_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 14)) % 256 = 121 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 14 ≡ 121 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_15_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 15)) % 256 = 107 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 15 ≡ 107 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_16_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 16)) % 256 = 65 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 16 ≡ 65 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_17_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 17)) % 256 = 195 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 17 ≡ 195 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_18_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 18)) % 256 = 73 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 18 ≡ 73 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_19_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 19)) % 256 = 219 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 19 ≡ 219 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_20_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 20)) % 256 = 145 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 20 ≡ 145 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_21_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 21)) % 256 = 179 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 21 ≡ 179 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_22_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 22)) % 256 = 25 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 22 ≡ 25 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_23_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 23)) % 256 = 75 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 23 ≡ 75 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_24_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 24)) % 256 = 225 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 24 ≡ 225 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_25_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 25)) % 256 = 163 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 25 ≡ 163 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_26_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 26)) % 256 = 233 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 26 ≡ 233 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_27_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 27)) % 256 = 187 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 27 ≡ 187 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_28_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 28)) % 256 = 49 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 28 ≡ 49 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_29_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 29)) % 256 = 147 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 29 ≡ 147 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_30_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 30)) % 256 = 185 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 30 ≡ 185 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_31_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 31)) % 256 = 43 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 31 ≡ 43 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_32_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 32)) % 256 = 129 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 32 ≡ 129 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_33_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 33)) % 256 = 131 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 33 ≡ 131 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_34_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 34)) % 256 = 137 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 34 ≡ 137 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_35_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 35)) % 256 = 155 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 35 ≡ 155 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_36_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 36)) % 256 = 209 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 36 ≡ 209 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_37_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 37)) % 256 = 115 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 37 ≡ 115 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_38_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 38)) % 256 = 89 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 38 ≡ 89 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_39_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 39)) % 256 = 11 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 39 ≡ 11 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_40_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 40)) % 256 = 33 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 40 ≡ 33 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_41_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 41)) % 256 = 99 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 41 ≡ 99 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_42_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 42)) % 256 = 41 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 42 ≡ 41 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_43_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 43)) % 256 = 123 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 43 ≡ 123 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_44_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 44)) % 256 = 113 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 44 ≡ 113 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_45_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 45)) % 256 = 83 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 45 ≡ 83 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_46_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 46)) % 256 = 249 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 46 ≡ 249 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_47_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 47)) % 256 = 235 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 47 ≡ 235 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_48_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 48)) % 256 = 193 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 48 ≡ 193 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_49_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 49)) % 256 = 67 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 49 ≡ 67 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_50_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 50)) % 256 = 201 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 50 ≡ 201 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_51_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 51)) % 256 = 91 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 51 ≡ 91 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_52_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 52)) % 256 = 17 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 52 ≡ 17 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_53_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 53)) % 256 = 51 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 53 ≡ 51 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_54_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 54)) % 256 = 153 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 54 ≡ 153 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_55_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 55)) % 256 = 203 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 55 ≡ 203 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_56_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 56)) % 256 = 97 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 56 ≡ 97 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_57_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 57)) % 256 = 35 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 57 ≡ 35 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_58_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 58)) % 256 = 105 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 58 ≡ 105 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_59_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 59)) % 256 = 59 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 59 ≡ 59 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_60_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 60)) % 256 = 177 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 60 ≡ 177 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_61_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 61)) % 256 = 19 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 61 ≡ 19 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_62_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 62)) % 256 = 57 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 62 ≡ 57 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_sixty_four_mul_add_63_mod_two_hundred_fifty_six (m : ℕ) :
    (3 ^ (64 * m + 63)) % 256 = 171 := by
  have h1 : 3 ^ (64 * m) ≡ 1 [MOD 256] := by
    have hb := pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 63 ≡ 171 [MOD 256] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

end Collatz.Community.Ledger.HPeelPowMod256
