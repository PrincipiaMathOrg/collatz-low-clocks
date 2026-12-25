import Mathlib
import Collatz.Community.Ledger.HPeelPowMod1024A
import Collatz.Community.Ledger.HPeelMod1024

/- HPeelPowMod1024B companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPowMod1024B

theorem pow_three_two_hundred_fifty_six_mul_add_64_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 64)) % 1024 = 257 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 64 ≡ 257 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_65_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 65)) % 1024 = 771 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 65 ≡ 771 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_66_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 66)) % 1024 = 265 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 66 ≡ 265 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_67_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 67)) % 1024 = 795 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 67 ≡ 795 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_68_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 68)) % 1024 = 337 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 68 ≡ 337 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_69_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 69)) % 1024 = 1011 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 69 ≡ 1011 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_70_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 70)) % 1024 = 985 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 70 ≡ 985 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_71_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 71)) % 1024 = 907 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 71 ≡ 907 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_72_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 72)) % 1024 = 673 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 72 ≡ 673 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_73_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 73)) % 1024 = 995 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 73 ≡ 995 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_74_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 74)) % 1024 = 937 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 74 ≡ 937 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_75_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 75)) % 1024 = 763 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 75 ≡ 763 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_76_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 76)) % 1024 = 241 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 76 ≡ 241 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_77_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 77)) % 1024 = 723 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 77 ≡ 723 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_78_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 78)) % 1024 = 121 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 78 ≡ 121 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_79_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 79)) % 1024 = 363 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 79 ≡ 363 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_80_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 80)) % 1024 = 65 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 80 ≡ 65 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_81_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 81)) % 1024 = 195 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 81 ≡ 195 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_82_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 82)) % 1024 = 585 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 82 ≡ 585 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_83_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 83)) % 1024 = 731 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 83 ≡ 731 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_84_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 84)) % 1024 = 145 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 84 ≡ 145 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_85_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 85)) % 1024 = 435 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 85 ≡ 435 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_86_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 86)) % 1024 = 281 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 86 ≡ 281 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_87_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 87)) % 1024 = 843 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 87 ≡ 843 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_88_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 88)) % 1024 = 481 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 88 ≡ 481 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_89_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 89)) % 1024 = 419 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 89 ≡ 419 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_90_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 90)) % 1024 = 233 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 90 ≡ 233 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_91_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 91)) % 1024 = 699 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 91 ≡ 699 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_92_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 92)) % 1024 = 49 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 92 ≡ 49 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_93_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 93)) % 1024 = 147 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 93 ≡ 147 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_94_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 94)) % 1024 = 441 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 94 ≡ 441 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_95_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 95)) % 1024 = 299 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 95 ≡ 299 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_96_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 96)) % 1024 = 897 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 96 ≡ 897 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_97_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 97)) % 1024 = 643 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 97 ≡ 643 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_98_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 98)) % 1024 = 905 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 98 ≡ 905 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_99_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 99)) % 1024 = 667 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 99 ≡ 667 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_100_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 100)) % 1024 = 977 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 100 ≡ 977 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_101_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 101)) % 1024 = 883 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 101 ≡ 883 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_102_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 102)) % 1024 = 601 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 102 ≡ 601 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_103_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 103)) % 1024 = 779 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 103 ≡ 779 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_104_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 104)) % 1024 = 289 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 104 ≡ 289 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_105_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 105)) % 1024 = 867 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 105 ≡ 867 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_106_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 106)) % 1024 = 553 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 106 ≡ 553 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_107_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 107)) % 1024 = 635 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 107 ≡ 635 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_108_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 108)) % 1024 = 881 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 108 ≡ 881 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_109_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 109)) % 1024 = 595 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 109 ≡ 595 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_110_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 110)) % 1024 = 761 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 110 ≡ 761 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_111_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 111)) % 1024 = 235 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 111 ≡ 235 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_112_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 112)) % 1024 = 705 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 112 ≡ 705 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_113_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 113)) % 1024 = 67 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 113 ≡ 67 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_114_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 114)) % 1024 = 201 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 114 ≡ 201 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_115_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 115)) % 1024 = 603 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 115 ≡ 603 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_116_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 116)) % 1024 = 785 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 116 ≡ 785 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_117_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 117)) % 1024 = 307 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 117 ≡ 307 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_118_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 118)) % 1024 = 921 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 118 ≡ 921 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_119_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 119)) % 1024 = 715 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 119 ≡ 715 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_120_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 120)) % 1024 = 97 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 120 ≡ 97 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_121_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 121)) % 1024 = 291 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 121 ≡ 291 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_122_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 122)) % 1024 = 873 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 122 ≡ 873 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_123_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 123)) % 1024 = 571 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 123 ≡ 571 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_124_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 124)) % 1024 = 689 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 124 ≡ 689 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_125_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 125)) % 1024 = 19 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 125 ≡ 19 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_126_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 126)) % 1024 = 57 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 126 ≡ 57 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_127_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 127)) % 1024 = 171 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 127 ≡ 171 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

end Collatz.Community.Ledger.HPeelPowMod1024B
