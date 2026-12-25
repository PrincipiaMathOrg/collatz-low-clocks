import Mathlib
import Collatz.Community.Ledger.HPeelPowMod1024A
import Collatz.Community.Ledger.HPeelMod1024

/- HPeelBMod1024A companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBMod1024A

open Collatz.Community.Ledger.HPeelMod1024
open Collatz.Community.Ledger.HPeelPowMod1024A

theorem b_mod_one_thousand_twenty_four_eq_1023_of_ten_le_run_0 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m) :
    b (j + k) % 1024 = 1023 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 1 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_1021_of_ten_le_run_1 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 1) :
    b (j + k) % 1024 = 1021 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 3 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_1_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_1015_of_ten_le_run_2 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 2) :
    b (j + k) % 1024 = 1015 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 9 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_2_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_997_of_ten_le_run_3 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 3) :
    b (j + k) % 1024 = 997 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 27 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_3_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_943_of_ten_le_run_4 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 4) :
    b (j + k) % 1024 = 943 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 81 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_4_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_781_of_ten_le_run_5 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 5) :
    b (j + k) % 1024 = 781 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 243 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_5_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_295_of_ten_le_run_6 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 6) :
    b (j + k) % 1024 = 295 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 729 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_6_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_885_of_ten_le_run_7 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 7) :
    b (j + k) % 1024 = 885 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 139 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_7_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_607_of_ten_le_run_8 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 8) :
    b (j + k) % 1024 = 607 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 417 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_8_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_797_of_ten_le_run_9 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 9) :
    b (j + k) % 1024 = 797 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 227 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_9_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_343_of_ten_le_run_10 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 10) :
    b (j + k) % 1024 = 343 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 681 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_10_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_5_of_ten_le_run_11 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 11) :
    b (j + k) % 1024 = 5 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 1019 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_11_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_15_of_ten_le_run_12 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 12) :
    b (j + k) % 1024 = 15 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 1009 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_12_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_45_of_ten_le_run_13 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 13) :
    b (j + k) % 1024 = 45 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 979 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_13_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_135_of_ten_le_run_14 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 14) :
    b (j + k) % 1024 = 135 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 889 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_14_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_405_of_ten_le_run_15 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 15) :
    b (j + k) % 1024 = 405 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 619 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_15_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_191_of_ten_le_run_16 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 16) :
    b (j + k) % 1024 = 191 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 833 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_16_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_573_of_ten_le_run_17 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 17) :
    b (j + k) % 1024 = 573 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 451 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_17_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_695_of_ten_le_run_18 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 18) :
    b (j + k) % 1024 = 695 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 329 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_18_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_37_of_ten_le_run_19 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 19) :
    b (j + k) % 1024 = 37 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 987 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_19_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_111_of_ten_le_run_20 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 20) :
    b (j + k) % 1024 = 111 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 913 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_20_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_333_of_ten_le_run_21 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 21) :
    b (j + k) % 1024 = 333 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 691 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_21_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_999_of_ten_le_run_22 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 22) :
    b (j + k) % 1024 = 999 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 25 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_22_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_949_of_ten_le_run_23 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 23) :
    b (j + k) % 1024 = 949 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 75 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_23_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_799_of_ten_le_run_24 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 24) :
    b (j + k) % 1024 = 799 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 225 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_24_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_349_of_ten_le_run_25 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 25) :
    b (j + k) % 1024 = 349 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 675 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_25_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_23_of_ten_le_run_26 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 26) :
    b (j + k) % 1024 = 23 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 1001 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_26_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_69_of_ten_le_run_27 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 27) :
    b (j + k) % 1024 = 69 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 955 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_27_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_207_of_ten_le_run_28 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 28) :
    b (j + k) % 1024 = 207 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 817 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_28_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_621_of_ten_le_run_29 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 29) :
    b (j + k) % 1024 = 621 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 403 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_29_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_839_of_ten_le_run_30 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 30) :
    b (j + k) % 1024 = 839 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 185 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_30_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_469_of_ten_le_run_31 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 31) :
    b (j + k) % 1024 = 469 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 555 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_31_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_383_of_ten_le_run_32 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 32) :
    b (j + k) % 1024 = 383 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 641 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_32_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_125_of_ten_le_run_33 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 33) :
    b (j + k) % 1024 = 125 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 899 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_33_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_375_of_ten_le_run_34 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 34) :
    b (j + k) % 1024 = 375 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 649 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_34_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_101_of_ten_le_run_35 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 35) :
    b (j + k) % 1024 = 101 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 923 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_35_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_303_of_ten_le_run_36 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 36) :
    b (j + k) % 1024 = 303 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 721 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_36_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_909_of_ten_le_run_37 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 37) :
    b (j + k) % 1024 = 909 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 115 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_37_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_679_of_ten_le_run_38 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 38) :
    b (j + k) % 1024 = 679 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 345 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_38_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_1013_of_ten_le_run_39 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 39) :
    b (j + k) % 1024 = 1013 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 11 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_39_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_991_of_ten_le_run_40 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 40) :
    b (j + k) % 1024 = 991 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 33 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_40_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_925_of_ten_le_run_41 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 41) :
    b (j + k) % 1024 = 925 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 99 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_41_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_727_of_ten_le_run_42 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 42) :
    b (j + k) % 1024 = 727 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 297 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_42_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_133_of_ten_le_run_43 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 43) :
    b (j + k) % 1024 = 133 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 891 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_43_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_399_of_ten_le_run_44 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 44) :
    b (j + k) % 1024 = 399 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 625 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_44_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_173_of_ten_le_run_45 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 45) :
    b (j + k) % 1024 = 173 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 851 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_45_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_519_of_ten_le_run_46 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 46) :
    b (j + k) % 1024 = 519 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 505 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_46_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_533_of_ten_le_run_47 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 47) :
    b (j + k) % 1024 = 533 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 491 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_47_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_575_of_ten_le_run_48 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 48) :
    b (j + k) % 1024 = 575 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 449 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_48_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_701_of_ten_le_run_49 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 49) :
    b (j + k) % 1024 = 701 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 323 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_49_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_55_of_ten_le_run_50 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 50) :
    b (j + k) % 1024 = 55 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 969 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_50_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_165_of_ten_le_run_51 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 51) :
    b (j + k) % 1024 = 165 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 859 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_51_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_495_of_ten_le_run_52 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 52) :
    b (j + k) % 1024 = 495 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 529 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_52_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_461_of_ten_le_run_53 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 53) :
    b (j + k) % 1024 = 461 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 563 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_53_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_359_of_ten_le_run_54 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 54) :
    b (j + k) % 1024 = 359 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 665 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_54_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_53_of_ten_le_run_55 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 55) :
    b (j + k) % 1024 = 53 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 971 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_55_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_159_of_ten_le_run_56 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 56) :
    b (j + k) % 1024 = 159 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 865 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_56_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_477_of_ten_le_run_57 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 57) :
    b (j + k) % 1024 = 477 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 547 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_57_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_407_of_ten_le_run_58 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 58) :
    b (j + k) % 1024 = 407 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 617 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_58_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_197_of_ten_le_run_59 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 59) :
    b (j + k) % 1024 = 197 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 827 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_59_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_591_of_ten_le_run_60 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 60) :
    b (j + k) % 1024 = 591 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 433 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_60_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_749_of_ten_le_run_61 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 61) :
    b (j + k) % 1024 = 749 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 275 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_61_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_199_of_ten_le_run_62 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 62) :
    b (j + k) % 1024 = 199 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 825 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_62_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_597_of_ten_le_run_63 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 63) :
    b (j + k) % 1024 = 597 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 427 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_63_mod_one_thousand_twenty_four m
  omega

end Collatz.Community.Ledger.HPeelBMod1024A
