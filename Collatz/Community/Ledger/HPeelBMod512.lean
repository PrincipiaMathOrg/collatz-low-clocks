import Mathlib
import Collatz.Community.Ledger.HPeelPowMod512

/- HPeelBMod512 companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBMod512

open Collatz.Community.Ledger.HPeelMod512
open Collatz.Community.Ledger.HPeelPowMod512

theorem b_mod_five_hundred_twelve_eq_511_of_nine_le_run_0 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m) :
    b (j + k) % 512 = 511 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 1 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_509_of_nine_le_run_1 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 1) :
    b (j + k) % 512 = 509 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 3 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_1_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_503_of_nine_le_run_2 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 2) :
    b (j + k) % 512 = 503 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 9 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_2_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_485_of_nine_le_run_3 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 3) :
    b (j + k) % 512 = 485 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 27 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_3_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_431_of_nine_le_run_4 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 4) :
    b (j + k) % 512 = 431 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 81 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_4_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_269_of_nine_le_run_5 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 5) :
    b (j + k) % 512 = 269 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 243 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_5_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_295_of_nine_le_run_6 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 6) :
    b (j + k) % 512 = 295 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 217 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_6_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_373_of_nine_le_run_7 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 7) :
    b (j + k) % 512 = 373 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 139 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_7_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_95_of_nine_le_run_8 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 8) :
    b (j + k) % 512 = 95 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 417 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_8_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_285_of_nine_le_run_9 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 9) :
    b (j + k) % 512 = 285 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 227 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_9_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_343_of_nine_le_run_10 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 10) :
    b (j + k) % 512 = 343 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 169 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_10_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_5_of_nine_le_run_11 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 11) :
    b (j + k) % 512 = 5 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 507 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_11_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_15_of_nine_le_run_12 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 12) :
    b (j + k) % 512 = 15 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 497 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_12_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_45_of_nine_le_run_13 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 13) :
    b (j + k) % 512 = 45 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 467 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_13_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_135_of_nine_le_run_14 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 14) :
    b (j + k) % 512 = 135 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 377 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_14_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_405_of_nine_le_run_15 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 15) :
    b (j + k) % 512 = 405 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 107 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_15_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_191_of_nine_le_run_16 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 16) :
    b (j + k) % 512 = 191 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 321 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_16_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_61_of_nine_le_run_17 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 17) :
    b (j + k) % 512 = 61 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 451 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_17_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_183_of_nine_le_run_18 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 18) :
    b (j + k) % 512 = 183 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 329 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_18_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_37_of_nine_le_run_19 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 19) :
    b (j + k) % 512 = 37 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 475 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_19_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_111_of_nine_le_run_20 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 20) :
    b (j + k) % 512 = 111 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 401 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_20_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_333_of_nine_le_run_21 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 21) :
    b (j + k) % 512 = 333 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 179 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_21_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_487_of_nine_le_run_22 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 22) :
    b (j + k) % 512 = 487 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 25 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_22_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_437_of_nine_le_run_23 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 23) :
    b (j + k) % 512 = 437 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 75 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_23_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_287_of_nine_le_run_24 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 24) :
    b (j + k) % 512 = 287 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 225 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_24_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_349_of_nine_le_run_25 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 25) :
    b (j + k) % 512 = 349 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 163 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_25_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_23_of_nine_le_run_26 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 26) :
    b (j + k) % 512 = 23 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 489 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_26_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_69_of_nine_le_run_27 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 27) :
    b (j + k) % 512 = 69 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 443 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_27_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_207_of_nine_le_run_28 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 28) :
    b (j + k) % 512 = 207 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 305 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_28_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_109_of_nine_le_run_29 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 29) :
    b (j + k) % 512 = 109 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 403 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_29_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_327_of_nine_le_run_30 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 30) :
    b (j + k) % 512 = 327 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 185 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_30_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_469_of_nine_le_run_31 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 31) :
    b (j + k) % 512 = 469 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 43 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_31_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_383_of_nine_le_run_32 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 32) :
    b (j + k) % 512 = 383 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 129 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_32_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_125_of_nine_le_run_33 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 33) :
    b (j + k) % 512 = 125 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 387 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_33_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_375_of_nine_le_run_34 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 34) :
    b (j + k) % 512 = 375 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 137 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_34_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_101_of_nine_le_run_35 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 35) :
    b (j + k) % 512 = 101 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 411 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_35_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_303_of_nine_le_run_36 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 36) :
    b (j + k) % 512 = 303 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 209 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_36_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_397_of_nine_le_run_37 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 37) :
    b (j + k) % 512 = 397 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 115 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_37_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_167_of_nine_le_run_38 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 38) :
    b (j + k) % 512 = 167 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 345 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_38_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_501_of_nine_le_run_39 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 39) :
    b (j + k) % 512 = 501 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 11 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_39_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_479_of_nine_le_run_40 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 40) :
    b (j + k) % 512 = 479 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 33 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_40_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_413_of_nine_le_run_41 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 41) :
    b (j + k) % 512 = 413 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 99 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_41_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_215_of_nine_le_run_42 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 42) :
    b (j + k) % 512 = 215 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 297 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_42_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_133_of_nine_le_run_43 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 43) :
    b (j + k) % 512 = 133 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 379 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_43_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_399_of_nine_le_run_44 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 44) :
    b (j + k) % 512 = 399 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 113 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_44_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_173_of_nine_le_run_45 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 45) :
    b (j + k) % 512 = 173 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 339 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_45_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_7_of_nine_le_run_46 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 46) :
    b (j + k) % 512 = 7 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 505 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_46_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_21_of_nine_le_run_47 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 47) :
    b (j + k) % 512 = 21 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 491 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_47_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_63_of_nine_le_run_48 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 48) :
    b (j + k) % 512 = 63 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 449 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_48_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_189_of_nine_le_run_49 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 49) :
    b (j + k) % 512 = 189 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 323 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_49_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_55_of_nine_le_run_50 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 50) :
    b (j + k) % 512 = 55 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 457 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_50_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_165_of_nine_le_run_51 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 51) :
    b (j + k) % 512 = 165 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 347 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_51_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_495_of_nine_le_run_52 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 52) :
    b (j + k) % 512 = 495 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 17 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_52_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_461_of_nine_le_run_53 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 53) :
    b (j + k) % 512 = 461 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 51 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_53_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_359_of_nine_le_run_54 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 54) :
    b (j + k) % 512 = 359 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 153 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_54_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_53_of_nine_le_run_55 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 55) :
    b (j + k) % 512 = 53 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 459 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_55_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_159_of_nine_le_run_56 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 56) :
    b (j + k) % 512 = 159 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 353 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_56_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_477_of_nine_le_run_57 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 57) :
    b (j + k) % 512 = 477 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 35 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_57_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_407_of_nine_le_run_58 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 58) :
    b (j + k) % 512 = 407 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 105 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_58_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_197_of_nine_le_run_59 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 59) :
    b (j + k) % 512 = 197 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 315 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_59_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_79_of_nine_le_run_60 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 60) :
    b (j + k) % 512 = 79 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 433 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_60_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_237_of_nine_le_run_61 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 61) :
    b (j + k) % 512 = 237 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 275 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_61_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_199_of_nine_le_run_62 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 62) :
    b (j + k) % 512 = 199 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 313 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_62_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_85_of_nine_le_run_63 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 63) :
    b (j + k) % 512 = 85 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 427 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_63_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_255_of_nine_le_run_64 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 64) :
    b (j + k) % 512 = 255 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 257 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_64_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_253_of_nine_le_run_65 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 65) :
    b (j + k) % 512 = 253 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 259 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_65_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_247_of_nine_le_run_66 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 66) :
    b (j + k) % 512 = 247 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 265 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_66_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_229_of_nine_le_run_67 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 67) :
    b (j + k) % 512 = 229 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 283 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_67_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_175_of_nine_le_run_68 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 68) :
    b (j + k) % 512 = 175 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 337 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_68_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_13_of_nine_le_run_69 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 69) :
    b (j + k) % 512 = 13 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 499 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_69_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_39_of_nine_le_run_70 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 70) :
    b (j + k) % 512 = 39 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 473 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_70_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_117_of_nine_le_run_71 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 71) :
    b (j + k) % 512 = 117 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 395 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_71_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_351_of_nine_le_run_72 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 72) :
    b (j + k) % 512 = 351 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 161 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_72_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_29_of_nine_le_run_73 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 73) :
    b (j + k) % 512 = 29 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 483 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_73_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_87_of_nine_le_run_74 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 74) :
    b (j + k) % 512 = 87 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 425 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_74_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_261_of_nine_le_run_75 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 75) :
    b (j + k) % 512 = 261 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 251 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_75_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_271_of_nine_le_run_76 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 76) :
    b (j + k) % 512 = 271 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 241 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_76_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_301_of_nine_le_run_77 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 77) :
    b (j + k) % 512 = 301 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 211 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_77_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_391_of_nine_le_run_78 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 78) :
    b (j + k) % 512 = 391 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 121 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_78_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_149_of_nine_le_run_79 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 79) :
    b (j + k) % 512 = 149 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 363 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_79_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_447_of_nine_le_run_80 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 80) :
    b (j + k) % 512 = 447 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 65 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_80_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_317_of_nine_le_run_81 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 81) :
    b (j + k) % 512 = 317 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 195 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_81_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_439_of_nine_le_run_82 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 82) :
    b (j + k) % 512 = 439 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 73 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_82_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_293_of_nine_le_run_83 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 83) :
    b (j + k) % 512 = 293 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 219 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_83_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_367_of_nine_le_run_84 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 84) :
    b (j + k) % 512 = 367 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 145 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_84_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_77_of_nine_le_run_85 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 85) :
    b (j + k) % 512 = 77 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 435 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_85_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_231_of_nine_le_run_86 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 86) :
    b (j + k) % 512 = 231 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 281 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_86_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_181_of_nine_le_run_87 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 87) :
    b (j + k) % 512 = 181 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 331 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_87_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_31_of_nine_le_run_88 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 88) :
    b (j + k) % 512 = 31 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 481 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_88_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_93_of_nine_le_run_89 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 89) :
    b (j + k) % 512 = 93 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 419 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_89_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_279_of_nine_le_run_90 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 90) :
    b (j + k) % 512 = 279 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 233 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_90_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_325_of_nine_le_run_91 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 91) :
    b (j + k) % 512 = 325 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 187 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_91_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_463_of_nine_le_run_92 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 92) :
    b (j + k) % 512 = 463 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 49 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_92_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_365_of_nine_le_run_93 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 93) :
    b (j + k) % 512 = 365 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 147 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_93_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_71_of_nine_le_run_94 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 94) :
    b (j + k) % 512 = 71 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 441 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_94_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_213_of_nine_le_run_95 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 95) :
    b (j + k) % 512 = 213 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 299 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_95_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_127_of_nine_le_run_96 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 96) :
    b (j + k) % 512 = 127 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 385 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_96_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_381_of_nine_le_run_97 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 97) :
    b (j + k) % 512 = 381 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 131 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_97_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_119_of_nine_le_run_98 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 98) :
    b (j + k) % 512 = 119 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 393 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_98_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_357_of_nine_le_run_99 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 99) :
    b (j + k) % 512 = 357 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 155 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_99_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_47_of_nine_le_run_100 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 100) :
    b (j + k) % 512 = 47 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 465 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_100_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_141_of_nine_le_run_101 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 101) :
    b (j + k) % 512 = 141 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 371 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_101_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_423_of_nine_le_run_102 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 102) :
    b (j + k) % 512 = 423 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 89 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_102_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_245_of_nine_le_run_103 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 103) :
    b (j + k) % 512 = 245 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 267 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_103_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_223_of_nine_le_run_104 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 104) :
    b (j + k) % 512 = 223 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 289 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_104_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_157_of_nine_le_run_105 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 105) :
    b (j + k) % 512 = 157 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 355 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_105_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_471_of_nine_le_run_106 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 106) :
    b (j + k) % 512 = 471 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 41 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_106_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_389_of_nine_le_run_107 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 107) :
    b (j + k) % 512 = 389 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 123 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_107_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_143_of_nine_le_run_108 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 108) :
    b (j + k) % 512 = 143 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 369 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_108_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_429_of_nine_le_run_109 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 109) :
    b (j + k) % 512 = 429 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 83 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_109_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_263_of_nine_le_run_110 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 110) :
    b (j + k) % 512 = 263 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 249 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_110_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_277_of_nine_le_run_111 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 111) :
    b (j + k) % 512 = 277 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 235 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_111_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_319_of_nine_le_run_112 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 112) :
    b (j + k) % 512 = 319 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 193 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_112_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_445_of_nine_le_run_113 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 113) :
    b (j + k) % 512 = 445 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 67 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_113_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_311_of_nine_le_run_114 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 114) :
    b (j + k) % 512 = 311 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 201 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_114_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_421_of_nine_le_run_115 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 115) :
    b (j + k) % 512 = 421 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 91 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_115_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_239_of_nine_le_run_116 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 116) :
    b (j + k) % 512 = 239 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 273 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_116_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_205_of_nine_le_run_117 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 117) :
    b (j + k) % 512 = 205 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 307 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_117_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_103_of_nine_le_run_118 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 118) :
    b (j + k) % 512 = 103 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 409 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_118_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_309_of_nine_le_run_119 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 119) :
    b (j + k) % 512 = 309 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 203 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_119_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_415_of_nine_le_run_120 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 120) :
    b (j + k) % 512 = 415 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 97 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_120_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_221_of_nine_le_run_121 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 121) :
    b (j + k) % 512 = 221 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 291 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_121_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_151_of_nine_le_run_122 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 122) :
    b (j + k) % 512 = 151 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 361 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_122_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_453_of_nine_le_run_123 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 123) :
    b (j + k) % 512 = 453 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 59 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_123_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_335_of_nine_le_run_124 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 124) :
    b (j + k) % 512 = 335 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 177 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_124_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_493_of_nine_le_run_125 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 125) :
    b (j + k) % 512 = 493 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 19 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_125_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_455_of_nine_le_run_126 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 126) :
    b (j + k) % 512 = 455 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 57 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_126_mod_five_hundred_twelve m
  omega

theorem b_mod_five_hundred_twelve_eq_341_of_nine_le_run_127 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 128 * m + 127) :
    b (j + k) % 512 = 341 := by
  have h1 := size_mod_five_hundred_twelve_of_nine_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 512 = 171 := by
    rw [hm]
    exact pow_three_one_hundred_twenty_eight_mul_add_127_mod_five_hundred_twelve m
  omega

end Collatz.Community.Ledger.HPeelBMod512
