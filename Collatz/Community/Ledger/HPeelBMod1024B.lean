import Mathlib
import Collatz.Community.Ledger.HPeelPowMod1024B
import Collatz.Community.Ledger.HPeelMod1024

/- HPeelBMod1024B companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBMod1024B

open Collatz.Community.Ledger.HPeelMod1024
open Collatz.Community.Ledger.HPeelPowMod1024B

theorem b_mod_one_thousand_twenty_four_eq_767_of_ten_le_run_64 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 64) :
    b (j + k) % 1024 = 767 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 257 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_64_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_253_of_ten_le_run_65 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 65) :
    b (j + k) % 1024 = 253 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 771 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_65_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_759_of_ten_le_run_66 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 66) :
    b (j + k) % 1024 = 759 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 265 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_66_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_229_of_ten_le_run_67 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 67) :
    b (j + k) % 1024 = 229 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 795 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_67_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_687_of_ten_le_run_68 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 68) :
    b (j + k) % 1024 = 687 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 337 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_68_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_13_of_ten_le_run_69 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 69) :
    b (j + k) % 1024 = 13 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 1011 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_69_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_39_of_ten_le_run_70 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 70) :
    b (j + k) % 1024 = 39 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 985 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_70_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_117_of_ten_le_run_71 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 71) :
    b (j + k) % 1024 = 117 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 907 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_71_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_351_of_ten_le_run_72 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 72) :
    b (j + k) % 1024 = 351 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 673 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_72_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_29_of_ten_le_run_73 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 73) :
    b (j + k) % 1024 = 29 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 995 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_73_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_87_of_ten_le_run_74 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 74) :
    b (j + k) % 1024 = 87 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 937 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_74_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_261_of_ten_le_run_75 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 75) :
    b (j + k) % 1024 = 261 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 763 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_75_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_783_of_ten_le_run_76 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 76) :
    b (j + k) % 1024 = 783 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 241 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_76_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_301_of_ten_le_run_77 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 77) :
    b (j + k) % 1024 = 301 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 723 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_77_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_903_of_ten_le_run_78 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 78) :
    b (j + k) % 1024 = 903 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 121 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_78_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_661_of_ten_le_run_79 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 79) :
    b (j + k) % 1024 = 661 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 363 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_79_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_959_of_ten_le_run_80 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 80) :
    b (j + k) % 1024 = 959 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 65 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_80_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_829_of_ten_le_run_81 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 81) :
    b (j + k) % 1024 = 829 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 195 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_81_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_439_of_ten_le_run_82 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 82) :
    b (j + k) % 1024 = 439 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 585 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_82_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_293_of_ten_le_run_83 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 83) :
    b (j + k) % 1024 = 293 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 731 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_83_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_879_of_ten_le_run_84 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 84) :
    b (j + k) % 1024 = 879 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 145 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_84_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_589_of_ten_le_run_85 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 85) :
    b (j + k) % 1024 = 589 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 435 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_85_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_743_of_ten_le_run_86 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 86) :
    b (j + k) % 1024 = 743 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 281 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_86_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_181_of_ten_le_run_87 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 87) :
    b (j + k) % 1024 = 181 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 843 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_87_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_543_of_ten_le_run_88 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 88) :
    b (j + k) % 1024 = 543 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 481 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_88_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_605_of_ten_le_run_89 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 89) :
    b (j + k) % 1024 = 605 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 419 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_89_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_791_of_ten_le_run_90 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 90) :
    b (j + k) % 1024 = 791 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 233 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_90_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_325_of_ten_le_run_91 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 91) :
    b (j + k) % 1024 = 325 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 699 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_91_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_975_of_ten_le_run_92 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 92) :
    b (j + k) % 1024 = 975 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 49 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_92_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_877_of_ten_le_run_93 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 93) :
    b (j + k) % 1024 = 877 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 147 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_93_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_583_of_ten_le_run_94 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 94) :
    b (j + k) % 1024 = 583 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 441 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_94_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_725_of_ten_le_run_95 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 95) :
    b (j + k) % 1024 = 725 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 299 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_95_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_127_of_ten_le_run_96 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 96) :
    b (j + k) % 1024 = 127 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 897 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_96_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_381_of_ten_le_run_97 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 97) :
    b (j + k) % 1024 = 381 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 643 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_97_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_119_of_ten_le_run_98 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 98) :
    b (j + k) % 1024 = 119 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 905 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_98_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_357_of_ten_le_run_99 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 99) :
    b (j + k) % 1024 = 357 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 667 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_99_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_47_of_ten_le_run_100 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 100) :
    b (j + k) % 1024 = 47 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 977 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_100_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_141_of_ten_le_run_101 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 101) :
    b (j + k) % 1024 = 141 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 883 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_101_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_423_of_ten_le_run_102 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 102) :
    b (j + k) % 1024 = 423 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 601 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_102_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_245_of_ten_le_run_103 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 103) :
    b (j + k) % 1024 = 245 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 779 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_103_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_735_of_ten_le_run_104 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 104) :
    b (j + k) % 1024 = 735 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 289 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_104_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_157_of_ten_le_run_105 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 105) :
    b (j + k) % 1024 = 157 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 867 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_105_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_471_of_ten_le_run_106 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 106) :
    b (j + k) % 1024 = 471 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 553 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_106_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_389_of_ten_le_run_107 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 107) :
    b (j + k) % 1024 = 389 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 635 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_107_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_143_of_ten_le_run_108 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 108) :
    b (j + k) % 1024 = 143 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 881 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_108_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_429_of_ten_le_run_109 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 109) :
    b (j + k) % 1024 = 429 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 595 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_109_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_263_of_ten_le_run_110 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 110) :
    b (j + k) % 1024 = 263 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 761 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_110_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_789_of_ten_le_run_111 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 111) :
    b (j + k) % 1024 = 789 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 235 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_111_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_319_of_ten_le_run_112 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 112) :
    b (j + k) % 1024 = 319 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 705 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_112_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_957_of_ten_le_run_113 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 113) :
    b (j + k) % 1024 = 957 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 67 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_113_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_823_of_ten_le_run_114 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 114) :
    b (j + k) % 1024 = 823 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 201 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_114_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_421_of_ten_le_run_115 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 115) :
    b (j + k) % 1024 = 421 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 603 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_115_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_239_of_ten_le_run_116 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 116) :
    b (j + k) % 1024 = 239 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 785 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_116_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_717_of_ten_le_run_117 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 117) :
    b (j + k) % 1024 = 717 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 307 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_117_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_103_of_ten_le_run_118 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 118) :
    b (j + k) % 1024 = 103 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 921 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_118_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_309_of_ten_le_run_119 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 119) :
    b (j + k) % 1024 = 309 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 715 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_119_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_927_of_ten_le_run_120 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 120) :
    b (j + k) % 1024 = 927 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 97 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_120_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_733_of_ten_le_run_121 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 121) :
    b (j + k) % 1024 = 733 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 291 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_121_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_151_of_ten_le_run_122 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 122) :
    b (j + k) % 1024 = 151 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 873 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_122_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_453_of_ten_le_run_123 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 123) :
    b (j + k) % 1024 = 453 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 571 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_123_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_335_of_ten_le_run_124 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 124) :
    b (j + k) % 1024 = 335 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 689 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_124_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_1005_of_ten_le_run_125 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 125) :
    b (j + k) % 1024 = 1005 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 19 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_125_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_967_of_ten_le_run_126 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 126) :
    b (j + k) % 1024 = 967 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 57 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_126_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_853_of_ten_le_run_127 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 127) :
    b (j + k) % 1024 = 853 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 171 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_127_mod_one_thousand_twenty_four m
  omega

end Collatz.Community.Ledger.HPeelBMod1024B
