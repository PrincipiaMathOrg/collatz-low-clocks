import Mathlib
import Collatz.Community.Ledger.HPeelPowMod256

/- HPeelBMod256 companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBMod256

open Collatz.Community.Ledger.HPeelMod256
open Collatz.Community.Ledger.HPeelPowMod256

theorem b_mod_two_hundred_fifty_six_eq_255_of_eight_le_run_0 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m) :
    b (j + k) % 256 = 255 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 1 := by
    rw [hm]
    exact pow_three_sixty_four_mul_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_253_of_eight_le_run_1 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 1) :
    b (j + k) % 256 = 253 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 3 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_1_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_247_of_eight_le_run_2 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 2) :
    b (j + k) % 256 = 247 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 9 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_2_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_229_of_eight_le_run_3 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 3) :
    b (j + k) % 256 = 229 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 27 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_3_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_175_of_eight_le_run_4 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 4) :
    b (j + k) % 256 = 175 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 81 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_4_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_13_of_eight_le_run_5 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 5) :
    b (j + k) % 256 = 13 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 243 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_5_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_39_of_eight_le_run_6 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 6) :
    b (j + k) % 256 = 39 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 217 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_6_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_117_of_eight_le_run_7 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 7) :
    b (j + k) % 256 = 117 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 139 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_7_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_95_of_eight_le_run_8 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 8) :
    b (j + k) % 256 = 95 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 161 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_8_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_29_of_eight_le_run_9 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 9) :
    b (j + k) % 256 = 29 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 227 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_9_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_87_of_eight_le_run_10 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 10) :
    b (j + k) % 256 = 87 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 169 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_10_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_5_of_eight_le_run_11 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 11) :
    b (j + k) % 256 = 5 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 251 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_11_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_15_of_eight_le_run_12 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 12) :
    b (j + k) % 256 = 15 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 241 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_12_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_45_of_eight_le_run_13 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 13) :
    b (j + k) % 256 = 45 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 211 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_13_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_135_of_eight_le_run_14 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 14) :
    b (j + k) % 256 = 135 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 121 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_14_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_149_of_eight_le_run_15 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 15) :
    b (j + k) % 256 = 149 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 107 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_15_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_191_of_eight_le_run_16 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 16) :
    b (j + k) % 256 = 191 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 65 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_16_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_61_of_eight_le_run_17 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 17) :
    b (j + k) % 256 = 61 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 195 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_17_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_183_of_eight_le_run_18 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 18) :
    b (j + k) % 256 = 183 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 73 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_18_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_37_of_eight_le_run_19 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 19) :
    b (j + k) % 256 = 37 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 219 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_19_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_111_of_eight_le_run_20 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 20) :
    b (j + k) % 256 = 111 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 145 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_20_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_77_of_eight_le_run_21 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 21) :
    b (j + k) % 256 = 77 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 179 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_21_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_231_of_eight_le_run_22 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 22) :
    b (j + k) % 256 = 231 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 25 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_22_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_181_of_eight_le_run_23 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 23) :
    b (j + k) % 256 = 181 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 75 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_23_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_31_of_eight_le_run_24 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 24) :
    b (j + k) % 256 = 31 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 225 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_24_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_93_of_eight_le_run_25 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 25) :
    b (j + k) % 256 = 93 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 163 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_25_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_23_of_eight_le_run_26 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 26) :
    b (j + k) % 256 = 23 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 233 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_26_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_69_of_eight_le_run_27 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 27) :
    b (j + k) % 256 = 69 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 187 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_27_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_207_of_eight_le_run_28 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 28) :
    b (j + k) % 256 = 207 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 49 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_28_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_109_of_eight_le_run_29 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 29) :
    b (j + k) % 256 = 109 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 147 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_29_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_71_of_eight_le_run_30 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 30) :
    b (j + k) % 256 = 71 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 185 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_30_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_213_of_eight_le_run_31 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 31) :
    b (j + k) % 256 = 213 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 43 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_31_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_127_of_eight_le_run_32 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 32) :
    b (j + k) % 256 = 127 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 129 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_32_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_125_of_eight_le_run_33 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 33) :
    b (j + k) % 256 = 125 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 131 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_33_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_119_of_eight_le_run_34 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 34) :
    b (j + k) % 256 = 119 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 137 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_34_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_101_of_eight_le_run_35 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 35) :
    b (j + k) % 256 = 101 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 155 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_35_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_47_of_eight_le_run_36 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 36) :
    b (j + k) % 256 = 47 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 209 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_36_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_141_of_eight_le_run_37 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 37) :
    b (j + k) % 256 = 141 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 115 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_37_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_167_of_eight_le_run_38 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 38) :
    b (j + k) % 256 = 167 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 89 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_38_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_245_of_eight_le_run_39 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 39) :
    b (j + k) % 256 = 245 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 11 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_39_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_223_of_eight_le_run_40 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 40) :
    b (j + k) % 256 = 223 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 33 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_40_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_157_of_eight_le_run_41 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 41) :
    b (j + k) % 256 = 157 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 99 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_41_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_215_of_eight_le_run_42 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 42) :
    b (j + k) % 256 = 215 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 41 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_42_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_133_of_eight_le_run_43 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 43) :
    b (j + k) % 256 = 133 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 123 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_43_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_143_of_eight_le_run_44 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 44) :
    b (j + k) % 256 = 143 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 113 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_44_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_173_of_eight_le_run_45 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 45) :
    b (j + k) % 256 = 173 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 83 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_45_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_7_of_eight_le_run_46 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 46) :
    b (j + k) % 256 = 7 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 249 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_46_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_21_of_eight_le_run_47 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 47) :
    b (j + k) % 256 = 21 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 235 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_47_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_63_of_eight_le_run_48 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 48) :
    b (j + k) % 256 = 63 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 193 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_48_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_189_of_eight_le_run_49 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 49) :
    b (j + k) % 256 = 189 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 67 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_49_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_55_of_eight_le_run_50 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 50) :
    b (j + k) % 256 = 55 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 201 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_50_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_165_of_eight_le_run_51 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 51) :
    b (j + k) % 256 = 165 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 91 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_51_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_239_of_eight_le_run_52 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 52) :
    b (j + k) % 256 = 239 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 17 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_52_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_205_of_eight_le_run_53 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 53) :
    b (j + k) % 256 = 205 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 51 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_53_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_103_of_eight_le_run_54 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 54) :
    b (j + k) % 256 = 103 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 153 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_54_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_53_of_eight_le_run_55 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 55) :
    b (j + k) % 256 = 53 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 203 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_55_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_159_of_eight_le_run_56 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 56) :
    b (j + k) % 256 = 159 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 97 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_56_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_221_of_eight_le_run_57 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 57) :
    b (j + k) % 256 = 221 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 35 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_57_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_151_of_eight_le_run_58 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 58) :
    b (j + k) % 256 = 151 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 105 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_58_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_197_of_eight_le_run_59 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 59) :
    b (j + k) % 256 = 197 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 59 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_59_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_79_of_eight_le_run_60 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 60) :
    b (j + k) % 256 = 79 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 177 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_60_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_237_of_eight_le_run_61 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 61) :
    b (j + k) % 256 = 237 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 19 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_61_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_199_of_eight_le_run_62 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 62) :
    b (j + k) % 256 = 199 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 57 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_62_mod_two_hundred_fifty_six m
  omega

theorem b_mod_two_hundred_fifty_six_eq_85_of_eight_le_run_63 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 64 * m + 63) :
    b (j + k) % 256 = 85 := by
  have h1 := size_mod_two_hundred_fifty_six_of_eight_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 256 = 171 := by
    rw [hm]
    exact pow_three_sixty_four_mul_add_63_mod_two_hundred_fifty_six m
  omega

end Collatz.Community.Ledger.HPeelBMod256
