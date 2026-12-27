import Mathlib
import Collatz.Community.Ledger.HPeelPowMod128

/- HPeelBMod128 companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBMod128

open Collatz.Community.Ledger.HPeelMod128
open Collatz.Community.Ledger.HPeelPowMod128

theorem b_mod_one_hundred_twenty_eight_eq_127_of_seven_le_run_0 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m) :
    b (j + k) % 128 = 127 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 1 := by
    rw [hm]
    exact pow_three_thirty_two_mul_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_125_of_seven_le_run_1 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 1) :
    b (j + k) % 128 = 125 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 3 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_1_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_119_of_seven_le_run_2 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 2) :
    b (j + k) % 128 = 119 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 9 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_2_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_101_of_seven_le_run_3 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 3) :
    b (j + k) % 128 = 101 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 27 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_3_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_47_of_seven_le_run_4 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 4) :
    b (j + k) % 128 = 47 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 81 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_4_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_13_of_seven_le_run_5 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 5) :
    b (j + k) % 128 = 13 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 115 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_5_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_39_of_seven_le_run_6 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 6) :
    b (j + k) % 128 = 39 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 89 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_6_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_117_of_seven_le_run_7 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 7) :
    b (j + k) % 128 = 117 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 11 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_7_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_95_of_seven_le_run_8 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 8) :
    b (j + k) % 128 = 95 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 33 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_8_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_29_of_seven_le_run_9 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 9) :
    b (j + k) % 128 = 29 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 99 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_9_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_87_of_seven_le_run_10 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 10) :
    b (j + k) % 128 = 87 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 41 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_10_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_5_of_seven_le_run_11 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 11) :
    b (j + k) % 128 = 5 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 123 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_11_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_15_of_seven_le_run_12 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 12) :
    b (j + k) % 128 = 15 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 113 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_12_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_45_of_seven_le_run_13 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 13) :
    b (j + k) % 128 = 45 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 83 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_13_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_7_of_seven_le_run_14 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 14) :
    b (j + k) % 128 = 7 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 121 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_14_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_21_of_seven_le_run_15 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 15) :
    b (j + k) % 128 = 21 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 107 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_15_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_63_of_seven_le_run_16 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 16) :
    b (j + k) % 128 = 63 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 65 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_16_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_61_of_seven_le_run_17 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 17) :
    b (j + k) % 128 = 61 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 67 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_17_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_55_of_seven_le_run_18 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 18) :
    b (j + k) % 128 = 55 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 73 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_18_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_37_of_seven_le_run_19 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 19) :
    b (j + k) % 128 = 37 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 91 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_19_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_111_of_seven_le_run_20 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 20) :
    b (j + k) % 128 = 111 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 17 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_20_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_77_of_seven_le_run_21 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 21) :
    b (j + k) % 128 = 77 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 51 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_21_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_103_of_seven_le_run_22 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 22) :
    b (j + k) % 128 = 103 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 25 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_22_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_53_of_seven_le_run_23 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 23) :
    b (j + k) % 128 = 53 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 75 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_23_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_31_of_seven_le_run_24 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 24) :
    b (j + k) % 128 = 31 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 97 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_24_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_93_of_seven_le_run_25 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 25) :
    b (j + k) % 128 = 93 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 35 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_25_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_23_of_seven_le_run_26 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 26) :
    b (j + k) % 128 = 23 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 105 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_26_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_69_of_seven_le_run_27 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 27) :
    b (j + k) % 128 = 69 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 59 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_27_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_79_of_seven_le_run_28 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 28) :
    b (j + k) % 128 = 79 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 49 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_28_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_109_of_seven_le_run_29 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 29) :
    b (j + k) % 128 = 109 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 19 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_29_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_71_of_seven_le_run_30 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 30) :
    b (j + k) % 128 = 71 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 57 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_30_mod_one_hundred_twenty_eight m
  omega

theorem b_mod_one_hundred_twenty_eight_eq_85_of_seven_le_run_31 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 7 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 32 * m + 31) :
    b (j + k) % 128 = 85 := by
  have h1 := size_mod_one_hundred_twenty_eight_of_seven_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 128 = 43 := by
    rw [hm]
    exact pow_three_thirty_two_mul_add_31_mod_one_hundred_twenty_eight m
  omega

end Collatz.Community.Ledger.HPeelBMod128
