import Mathlib
import Collatz.Community.Ledger.HPeelBMod256
import Collatz.Community.Ledger.HPeelMod512

/- HPeelPowMod512 companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPowMod512

theorem pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m)) % 512 = 1 := by
  have h : 3 ^ 128 ≡ 1 [MOD 512] := by decide
  have h2 := h.pow m
  rw [← pow_mul] at h2
  simpa [Nat.ModEq] using h2

theorem pow_three_one_hundred_twenty_eight_mul_add_1_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 1)) % 512 = 3 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 1 ≡ 3 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_2_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 2)) % 512 = 9 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 2 ≡ 9 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_3_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 3)) % 512 = 27 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 3 ≡ 27 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_4_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 4)) % 512 = 81 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 4 ≡ 81 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_5_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 5)) % 512 = 243 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 5 ≡ 243 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_6_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 6)) % 512 = 217 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 6 ≡ 217 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_7_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 7)) % 512 = 139 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 7 ≡ 139 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_8_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 8)) % 512 = 417 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 8 ≡ 417 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_9_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 9)) % 512 = 227 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 9 ≡ 227 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_10_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 10)) % 512 = 169 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 10 ≡ 169 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_11_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 11)) % 512 = 507 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 11 ≡ 507 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_12_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 12)) % 512 = 497 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 12 ≡ 497 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_13_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 13)) % 512 = 467 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 13 ≡ 467 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_14_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 14)) % 512 = 377 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 14 ≡ 377 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_15_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 15)) % 512 = 107 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 15 ≡ 107 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_16_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 16)) % 512 = 321 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 16 ≡ 321 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_17_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 17)) % 512 = 451 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 17 ≡ 451 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_18_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 18)) % 512 = 329 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 18 ≡ 329 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_19_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 19)) % 512 = 475 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 19 ≡ 475 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_20_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 20)) % 512 = 401 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 20 ≡ 401 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_21_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 21)) % 512 = 179 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 21 ≡ 179 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_22_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 22)) % 512 = 25 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 22 ≡ 25 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_23_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 23)) % 512 = 75 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 23 ≡ 75 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_24_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 24)) % 512 = 225 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 24 ≡ 225 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_25_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 25)) % 512 = 163 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 25 ≡ 163 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_26_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 26)) % 512 = 489 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 26 ≡ 489 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_27_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 27)) % 512 = 443 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 27 ≡ 443 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_28_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 28)) % 512 = 305 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 28 ≡ 305 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_29_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 29)) % 512 = 403 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 29 ≡ 403 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_30_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 30)) % 512 = 185 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 30 ≡ 185 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_31_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 31)) % 512 = 43 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 31 ≡ 43 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_32_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 32)) % 512 = 129 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 32 ≡ 129 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_33_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 33)) % 512 = 387 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 33 ≡ 387 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_34_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 34)) % 512 = 137 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 34 ≡ 137 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_35_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 35)) % 512 = 411 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 35 ≡ 411 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_36_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 36)) % 512 = 209 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 36 ≡ 209 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_37_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 37)) % 512 = 115 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 37 ≡ 115 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_38_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 38)) % 512 = 345 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 38 ≡ 345 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_39_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 39)) % 512 = 11 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 39 ≡ 11 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_40_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 40)) % 512 = 33 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 40 ≡ 33 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_41_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 41)) % 512 = 99 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 41 ≡ 99 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_42_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 42)) % 512 = 297 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 42 ≡ 297 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_43_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 43)) % 512 = 379 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 43 ≡ 379 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_44_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 44)) % 512 = 113 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 44 ≡ 113 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_45_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 45)) % 512 = 339 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 45 ≡ 339 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_46_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 46)) % 512 = 505 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 46 ≡ 505 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_47_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 47)) % 512 = 491 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 47 ≡ 491 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_48_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 48)) % 512 = 449 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 48 ≡ 449 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_49_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 49)) % 512 = 323 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 49 ≡ 323 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_50_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 50)) % 512 = 457 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 50 ≡ 457 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_51_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 51)) % 512 = 347 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 51 ≡ 347 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_52_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 52)) % 512 = 17 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 52 ≡ 17 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_53_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 53)) % 512 = 51 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 53 ≡ 51 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_54_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 54)) % 512 = 153 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 54 ≡ 153 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_55_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 55)) % 512 = 459 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 55 ≡ 459 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_56_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 56)) % 512 = 353 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 56 ≡ 353 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_57_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 57)) % 512 = 35 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 57 ≡ 35 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_58_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 58)) % 512 = 105 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 58 ≡ 105 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_59_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 59)) % 512 = 315 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 59 ≡ 315 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_60_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 60)) % 512 = 433 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 60 ≡ 433 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_61_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 61)) % 512 = 275 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 61 ≡ 275 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_62_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 62)) % 512 = 313 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 62 ≡ 313 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_63_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 63)) % 512 = 427 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 63 ≡ 427 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_64_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 64)) % 512 = 257 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 64 ≡ 257 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_65_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 65)) % 512 = 259 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 65 ≡ 259 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_66_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 66)) % 512 = 265 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 66 ≡ 265 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_67_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 67)) % 512 = 283 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 67 ≡ 283 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_68_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 68)) % 512 = 337 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 68 ≡ 337 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_69_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 69)) % 512 = 499 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 69 ≡ 499 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_70_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 70)) % 512 = 473 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 70 ≡ 473 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_71_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 71)) % 512 = 395 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 71 ≡ 395 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_72_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 72)) % 512 = 161 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 72 ≡ 161 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_73_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 73)) % 512 = 483 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 73 ≡ 483 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_74_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 74)) % 512 = 425 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 74 ≡ 425 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_75_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 75)) % 512 = 251 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 75 ≡ 251 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_76_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 76)) % 512 = 241 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 76 ≡ 241 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_77_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 77)) % 512 = 211 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 77 ≡ 211 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_78_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 78)) % 512 = 121 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 78 ≡ 121 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_79_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 79)) % 512 = 363 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 79 ≡ 363 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_80_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 80)) % 512 = 65 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 80 ≡ 65 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_81_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 81)) % 512 = 195 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 81 ≡ 195 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_82_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 82)) % 512 = 73 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 82 ≡ 73 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_83_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 83)) % 512 = 219 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 83 ≡ 219 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_84_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 84)) % 512 = 145 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 84 ≡ 145 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_85_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 85)) % 512 = 435 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 85 ≡ 435 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_86_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 86)) % 512 = 281 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 86 ≡ 281 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_87_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 87)) % 512 = 331 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 87 ≡ 331 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_88_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 88)) % 512 = 481 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 88 ≡ 481 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_89_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 89)) % 512 = 419 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 89 ≡ 419 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_90_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 90)) % 512 = 233 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 90 ≡ 233 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_91_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 91)) % 512 = 187 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 91 ≡ 187 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_92_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 92)) % 512 = 49 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 92 ≡ 49 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_93_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 93)) % 512 = 147 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 93 ≡ 147 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_94_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 94)) % 512 = 441 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 94 ≡ 441 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_95_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 95)) % 512 = 299 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 95 ≡ 299 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_96_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 96)) % 512 = 385 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 96 ≡ 385 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_97_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 97)) % 512 = 131 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 97 ≡ 131 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_98_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 98)) % 512 = 393 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 98 ≡ 393 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_99_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 99)) % 512 = 155 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 99 ≡ 155 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_100_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 100)) % 512 = 465 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 100 ≡ 465 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_101_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 101)) % 512 = 371 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 101 ≡ 371 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_102_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 102)) % 512 = 89 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 102 ≡ 89 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_103_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 103)) % 512 = 267 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 103 ≡ 267 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_104_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 104)) % 512 = 289 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 104 ≡ 289 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_105_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 105)) % 512 = 355 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 105 ≡ 355 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_106_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 106)) % 512 = 41 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 106 ≡ 41 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_107_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 107)) % 512 = 123 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 107 ≡ 123 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_108_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 108)) % 512 = 369 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 108 ≡ 369 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_109_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 109)) % 512 = 83 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 109 ≡ 83 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_110_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 110)) % 512 = 249 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 110 ≡ 249 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_111_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 111)) % 512 = 235 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 111 ≡ 235 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_112_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 112)) % 512 = 193 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 112 ≡ 193 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_113_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 113)) % 512 = 67 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 113 ≡ 67 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_114_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 114)) % 512 = 201 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 114 ≡ 201 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_115_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 115)) % 512 = 91 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 115 ≡ 91 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_116_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 116)) % 512 = 273 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 116 ≡ 273 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_117_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 117)) % 512 = 307 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 117 ≡ 307 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_118_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 118)) % 512 = 409 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 118 ≡ 409 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_119_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 119)) % 512 = 203 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 119 ≡ 203 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_120_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 120)) % 512 = 97 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 120 ≡ 97 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_121_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 121)) % 512 = 291 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 121 ≡ 291 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_122_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 122)) % 512 = 361 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 122 ≡ 361 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_123_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 123)) % 512 = 59 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 123 ≡ 59 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_124_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 124)) % 512 = 177 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 124 ≡ 177 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_125_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 125)) % 512 = 19 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 125 ≡ 19 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_126_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 126)) % 512 = 57 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 126 ≡ 57 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_one_hundred_twenty_eight_mul_add_127_mod_five_hundred_twelve (m : ℕ) :
    (3 ^ (128 * m + 127)) % 512 = 171 := by
  have h1 : 3 ^ (128 * m) ≡ 1 [MOD 512] := by
    have hb := pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 127 ≡ 171 [MOD 512] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

end Collatz.Community.Ledger.HPeelPowMod512
