import Mathlib
import Collatz.Community.Ledger.HPeelBMod64
import Collatz.Community.Ledger.HPeelMod128

/- HPeelPowMod128 companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPowMod128

theorem pow_three_thirty_two_mul_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m)) % 128 = 1 := by
  have h : 3 ^ 32 ≡ 1 [MOD 128] := by decide
  have h2 := h.pow m
  rw [← pow_mul] at h2
  simpa [Nat.ModEq] using h2

theorem pow_three_thirty_two_mul_add_1_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 1)) % 128 = 3 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 1 ≡ 3 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_2_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 2)) % 128 = 9 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 2 ≡ 9 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_3_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 3)) % 128 = 27 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 3 ≡ 27 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_4_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 4)) % 128 = 81 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 4 ≡ 81 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_5_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 5)) % 128 = 115 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 5 ≡ 115 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_6_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 6)) % 128 = 89 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 6 ≡ 89 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_7_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 7)) % 128 = 11 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 7 ≡ 11 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_8_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 8)) % 128 = 33 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 8 ≡ 33 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_9_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 9)) % 128 = 99 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 9 ≡ 99 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_10_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 10)) % 128 = 41 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 10 ≡ 41 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_11_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 11)) % 128 = 123 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 11 ≡ 123 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_12_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 12)) % 128 = 113 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 12 ≡ 113 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_13_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 13)) % 128 = 83 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 13 ≡ 83 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_14_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 14)) % 128 = 121 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 14 ≡ 121 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_15_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 15)) % 128 = 107 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 15 ≡ 107 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_16_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 16)) % 128 = 65 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 16 ≡ 65 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_17_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 17)) % 128 = 67 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 17 ≡ 67 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_18_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 18)) % 128 = 73 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 18 ≡ 73 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_19_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 19)) % 128 = 91 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 19 ≡ 91 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_20_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 20)) % 128 = 17 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 20 ≡ 17 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_21_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 21)) % 128 = 51 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 21 ≡ 51 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_22_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 22)) % 128 = 25 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 22 ≡ 25 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_23_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 23)) % 128 = 75 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 23 ≡ 75 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_24_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 24)) % 128 = 97 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 24 ≡ 97 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_25_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 25)) % 128 = 35 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 25 ≡ 35 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_26_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 26)) % 128 = 105 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 26 ≡ 105 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_27_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 27)) % 128 = 59 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 27 ≡ 59 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_28_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 28)) % 128 = 49 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 28 ≡ 49 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_29_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 29)) % 128 = 19 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 29 ≡ 19 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_30_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 30)) % 128 = 57 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 30 ≡ 57 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_thirty_two_mul_add_31_mod_one_hundred_twenty_eight (m : ℕ) :
    (3 ^ (32 * m + 31)) % 128 = 43 := by
  have h1 : 3 ^ (32 * m) ≡ 1 [MOD 128] := by
    have hb := pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 31 ≡ 43 [MOD 128] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

end Collatz.Community.Ledger.HPeelPowMod128
