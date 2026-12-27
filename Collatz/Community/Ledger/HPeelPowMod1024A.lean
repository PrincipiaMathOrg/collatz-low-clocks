import Mathlib
import Collatz.Community.Ledger.HPeelBMod512
import Collatz.Community.Ledger.HPeelMod1024

/- HPeelPowMod1024A companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPowMod1024A

theorem pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m)) % 1024 = 1 := by
  have h : 3 ^ 256 ≡ 1 [MOD 1024] := by decide
  have h2 := h.pow m
  rw [← pow_mul] at h2
  simpa [Nat.ModEq] using h2

theorem pow_three_two_hundred_fifty_six_mul_add_1_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 1)) % 1024 = 3 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 1 ≡ 3 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_2_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 2)) % 1024 = 9 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 2 ≡ 9 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_3_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 3)) % 1024 = 27 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 3 ≡ 27 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_4_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 4)) % 1024 = 81 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 4 ≡ 81 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_5_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 5)) % 1024 = 243 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 5 ≡ 243 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_6_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 6)) % 1024 = 729 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 6 ≡ 729 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_7_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 7)) % 1024 = 139 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 7 ≡ 139 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_8_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 8)) % 1024 = 417 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 8 ≡ 417 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_9_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 9)) % 1024 = 227 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 9 ≡ 227 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_10_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 10)) % 1024 = 681 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 10 ≡ 681 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_11_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 11)) % 1024 = 1019 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 11 ≡ 1019 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_12_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 12)) % 1024 = 1009 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 12 ≡ 1009 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_13_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 13)) % 1024 = 979 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 13 ≡ 979 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_14_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 14)) % 1024 = 889 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 14 ≡ 889 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_15_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 15)) % 1024 = 619 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 15 ≡ 619 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_16_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 16)) % 1024 = 833 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 16 ≡ 833 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_17_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 17)) % 1024 = 451 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 17 ≡ 451 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_18_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 18)) % 1024 = 329 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 18 ≡ 329 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_19_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 19)) % 1024 = 987 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 19 ≡ 987 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_20_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 20)) % 1024 = 913 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 20 ≡ 913 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_21_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 21)) % 1024 = 691 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 21 ≡ 691 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_22_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 22)) % 1024 = 25 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 22 ≡ 25 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_23_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 23)) % 1024 = 75 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 23 ≡ 75 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_24_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 24)) % 1024 = 225 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 24 ≡ 225 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_25_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 25)) % 1024 = 675 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 25 ≡ 675 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_26_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 26)) % 1024 = 1001 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 26 ≡ 1001 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_27_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 27)) % 1024 = 955 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 27 ≡ 955 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_28_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 28)) % 1024 = 817 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 28 ≡ 817 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_29_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 29)) % 1024 = 403 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 29 ≡ 403 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_30_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 30)) % 1024 = 185 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 30 ≡ 185 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_31_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 31)) % 1024 = 555 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 31 ≡ 555 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_32_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 32)) % 1024 = 641 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 32 ≡ 641 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_33_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 33)) % 1024 = 899 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 33 ≡ 899 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_34_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 34)) % 1024 = 649 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 34 ≡ 649 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_35_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 35)) % 1024 = 923 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 35 ≡ 923 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_36_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 36)) % 1024 = 721 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 36 ≡ 721 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_37_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 37)) % 1024 = 115 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 37 ≡ 115 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_38_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 38)) % 1024 = 345 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 38 ≡ 345 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_39_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 39)) % 1024 = 11 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 39 ≡ 11 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_40_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 40)) % 1024 = 33 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 40 ≡ 33 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_41_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 41)) % 1024 = 99 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 41 ≡ 99 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_42_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 42)) % 1024 = 297 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 42 ≡ 297 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_43_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 43)) % 1024 = 891 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 43 ≡ 891 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_44_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 44)) % 1024 = 625 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 44 ≡ 625 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_45_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 45)) % 1024 = 851 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 45 ≡ 851 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_46_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 46)) % 1024 = 505 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 46 ≡ 505 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_47_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 47)) % 1024 = 491 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 47 ≡ 491 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_48_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 48)) % 1024 = 449 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 48 ≡ 449 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_49_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 49)) % 1024 = 323 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 49 ≡ 323 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_50_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 50)) % 1024 = 969 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 50 ≡ 969 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_51_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 51)) % 1024 = 859 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 51 ≡ 859 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_52_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 52)) % 1024 = 529 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 52 ≡ 529 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_53_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 53)) % 1024 = 563 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 53 ≡ 563 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_54_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 54)) % 1024 = 665 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 54 ≡ 665 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_55_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 55)) % 1024 = 971 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 55 ≡ 971 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_56_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 56)) % 1024 = 865 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 56 ≡ 865 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_57_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 57)) % 1024 = 547 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 57 ≡ 547 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_58_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 58)) % 1024 = 617 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 58 ≡ 617 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_59_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 59)) % 1024 = 827 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 59 ≡ 827 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_60_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 60)) % 1024 = 433 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 60 ≡ 433 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_61_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 61)) % 1024 = 275 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 61 ≡ 275 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_62_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 62)) % 1024 = 825 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 62 ≡ 825 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_63_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 63)) % 1024 = 427 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 63 ≡ 427 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

end Collatz.Community.Ledger.HPeelPowMod1024A
