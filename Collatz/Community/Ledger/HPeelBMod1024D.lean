import Mathlib
import Collatz.Community.Ledger.HPeelPowMod1024D
import Collatz.Community.Ledger.HPeelMod1024

/- HPeelBMod1024D companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBMod1024D

open Collatz.Community.Ledger.HPeelMod1024
open Collatz.Community.Ledger.HPeelPowMod1024D

theorem b_mod_one_thousand_twenty_four_eq_255_of_ten_le_run_192 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 192) :
    b (j + k) % 1024 = 255 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 769 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_192_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_765_of_ten_le_run_193 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 193) :
    b (j + k) % 1024 = 765 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 259 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_193_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_247_of_ten_le_run_194 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 194) :
    b (j + k) % 1024 = 247 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 777 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_194_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_741_of_ten_le_run_195 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 195) :
    b (j + k) % 1024 = 741 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 283 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_195_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_175_of_ten_le_run_196 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 196) :
    b (j + k) % 1024 = 175 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 849 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_196_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_525_of_ten_le_run_197 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 197) :
    b (j + k) % 1024 = 525 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 499 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_197_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_551_of_ten_le_run_198 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 198) :
    b (j + k) % 1024 = 551 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 473 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_198_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_629_of_ten_le_run_199 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 199) :
    b (j + k) % 1024 = 629 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 395 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_199_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_863_of_ten_le_run_200 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 200) :
    b (j + k) % 1024 = 863 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 161 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_200_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_541_of_ten_le_run_201 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 201) :
    b (j + k) % 1024 = 541 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 483 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_201_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_599_of_ten_le_run_202 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 202) :
    b (j + k) % 1024 = 599 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 425 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_202_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_773_of_ten_le_run_203 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 203) :
    b (j + k) % 1024 = 773 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 251 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_203_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_271_of_ten_le_run_204 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 204) :
    b (j + k) % 1024 = 271 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 753 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_204_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_813_of_ten_le_run_205 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 205) :
    b (j + k) % 1024 = 813 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 211 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_205_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_391_of_ten_le_run_206 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 206) :
    b (j + k) % 1024 = 391 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 633 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_206_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_149_of_ten_le_run_207 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 207) :
    b (j + k) % 1024 = 149 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 875 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_207_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_447_of_ten_le_run_208 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 208) :
    b (j + k) % 1024 = 447 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 577 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_208_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_317_of_ten_le_run_209 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 209) :
    b (j + k) % 1024 = 317 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 707 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_209_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_951_of_ten_le_run_210 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 210) :
    b (j + k) % 1024 = 951 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 73 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_210_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_805_of_ten_le_run_211 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 211) :
    b (j + k) % 1024 = 805 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 219 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_211_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_367_of_ten_le_run_212 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 212) :
    b (j + k) % 1024 = 367 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 657 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_212_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_77_of_ten_le_run_213 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 213) :
    b (j + k) % 1024 = 77 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 947 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_213_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_231_of_ten_le_run_214 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 214) :
    b (j + k) % 1024 = 231 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 793 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_214_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_693_of_ten_le_run_215 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 215) :
    b (j + k) % 1024 = 693 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 331 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_215_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_31_of_ten_le_run_216 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 216) :
    b (j + k) % 1024 = 31 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 993 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_216_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_93_of_ten_le_run_217 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 217) :
    b (j + k) % 1024 = 93 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 931 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_217_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_279_of_ten_le_run_218 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 218) :
    b (j + k) % 1024 = 279 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 745 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_218_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_837_of_ten_le_run_219 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 219) :
    b (j + k) % 1024 = 837 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 187 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_219_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_463_of_ten_le_run_220 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 220) :
    b (j + k) % 1024 = 463 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 561 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_220_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_365_of_ten_le_run_221 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 221) :
    b (j + k) % 1024 = 365 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 659 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_221_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_71_of_ten_le_run_222 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 222) :
    b (j + k) % 1024 = 71 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 953 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_222_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_213_of_ten_le_run_223 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 223) :
    b (j + k) % 1024 = 213 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 811 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_223_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_639_of_ten_le_run_224 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 224) :
    b (j + k) % 1024 = 639 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 385 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_224_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_893_of_ten_le_run_225 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 225) :
    b (j + k) % 1024 = 893 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 131 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_225_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_631_of_ten_le_run_226 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 226) :
    b (j + k) % 1024 = 631 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 393 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_226_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_869_of_ten_le_run_227 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 227) :
    b (j + k) % 1024 = 869 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 155 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_227_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_559_of_ten_le_run_228 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 228) :
    b (j + k) % 1024 = 559 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 465 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_228_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_653_of_ten_le_run_229 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 229) :
    b (j + k) % 1024 = 653 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 371 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_229_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_935_of_ten_le_run_230 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 230) :
    b (j + k) % 1024 = 935 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 89 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_230_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_757_of_ten_le_run_231 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 231) :
    b (j + k) % 1024 = 757 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 267 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_231_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_223_of_ten_le_run_232 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 232) :
    b (j + k) % 1024 = 223 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 801 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_232_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_669_of_ten_le_run_233 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 233) :
    b (j + k) % 1024 = 669 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 355 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_233_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_983_of_ten_le_run_234 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 234) :
    b (j + k) % 1024 = 983 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 41 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_234_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_901_of_ten_le_run_235 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 235) :
    b (j + k) % 1024 = 901 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 123 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_235_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_655_of_ten_le_run_236 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 236) :
    b (j + k) % 1024 = 655 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 369 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_236_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_941_of_ten_le_run_237 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 237) :
    b (j + k) % 1024 = 941 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 83 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_237_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_775_of_ten_le_run_238 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 238) :
    b (j + k) % 1024 = 775 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 249 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_238_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_277_of_ten_le_run_239 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 239) :
    b (j + k) % 1024 = 277 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 747 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_239_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_831_of_ten_le_run_240 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 240) :
    b (j + k) % 1024 = 831 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 193 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_240_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_445_of_ten_le_run_241 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 241) :
    b (j + k) % 1024 = 445 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 579 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_241_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_311_of_ten_le_run_242 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 242) :
    b (j + k) % 1024 = 311 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 713 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_242_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_933_of_ten_le_run_243 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 243) :
    b (j + k) % 1024 = 933 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 91 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_243_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_751_of_ten_le_run_244 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 244) :
    b (j + k) % 1024 = 751 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 273 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_244_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_205_of_ten_le_run_245 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 245) :
    b (j + k) % 1024 = 205 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 819 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_245_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_615_of_ten_le_run_246 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 246) :
    b (j + k) % 1024 = 615 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 409 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_246_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_821_of_ten_le_run_247 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 247) :
    b (j + k) % 1024 = 821 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 203 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_247_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_415_of_ten_le_run_248 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 248) :
    b (j + k) % 1024 = 415 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 609 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_248_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_221_of_ten_le_run_249 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 249) :
    b (j + k) % 1024 = 221 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 803 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_249_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_663_of_ten_le_run_250 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 250) :
    b (j + k) % 1024 = 663 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 361 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_250_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_965_of_ten_le_run_251 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 251) :
    b (j + k) % 1024 = 965 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 59 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_251_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_847_of_ten_le_run_252 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 252) :
    b (j + k) % 1024 = 847 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 177 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_252_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_493_of_ten_le_run_253 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 253) :
    b (j + k) % 1024 = 493 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 531 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_253_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_455_of_ten_le_run_254 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 254) :
    b (j + k) % 1024 = 455 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 569 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_254_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_341_of_ten_le_run_255 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 255) :
    b (j + k) % 1024 = 341 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 683 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_255_mod_one_thousand_twenty_four m
  omega

end Collatz.Community.Ledger.HPeelBMod1024D
