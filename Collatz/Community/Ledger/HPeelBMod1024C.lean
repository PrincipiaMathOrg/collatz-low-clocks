import Mathlib
import Collatz.Community.Ledger.HPeelPowMod1024C
import Collatz.Community.Ledger.HPeelMod1024

/- HPeelBMod1024C companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBMod1024C

open Collatz.Community.Ledger.HPeelMod1024
open Collatz.Community.Ledger.HPeelPowMod1024C

theorem b_mod_one_thousand_twenty_four_eq_511_of_ten_le_run_128 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 128) :
    b (j + k) % 1024 = 511 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 513 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_128_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_509_of_ten_le_run_129 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 129) :
    b (j + k) % 1024 = 509 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 515 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_129_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_503_of_ten_le_run_130 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 130) :
    b (j + k) % 1024 = 503 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 521 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_130_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_485_of_ten_le_run_131 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 131) :
    b (j + k) % 1024 = 485 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 539 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_131_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_431_of_ten_le_run_132 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 132) :
    b (j + k) % 1024 = 431 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 593 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_132_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_269_of_ten_le_run_133 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 133) :
    b (j + k) % 1024 = 269 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 755 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_133_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_807_of_ten_le_run_134 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 134) :
    b (j + k) % 1024 = 807 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 217 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_134_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_373_of_ten_le_run_135 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 135) :
    b (j + k) % 1024 = 373 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 651 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_135_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_95_of_ten_le_run_136 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 136) :
    b (j + k) % 1024 = 95 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 929 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_136_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_285_of_ten_le_run_137 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 137) :
    b (j + k) % 1024 = 285 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 739 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_137_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_855_of_ten_le_run_138 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 138) :
    b (j + k) % 1024 = 855 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 169 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_138_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_517_of_ten_le_run_139 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 139) :
    b (j + k) % 1024 = 517 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 507 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_139_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_527_of_ten_le_run_140 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 140) :
    b (j + k) % 1024 = 527 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 497 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_140_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_557_of_ten_le_run_141 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 141) :
    b (j + k) % 1024 = 557 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 467 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_141_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_647_of_ten_le_run_142 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 142) :
    b (j + k) % 1024 = 647 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 377 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_142_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_917_of_ten_le_run_143 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 143) :
    b (j + k) % 1024 = 917 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 107 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_143_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_703_of_ten_le_run_144 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 144) :
    b (j + k) % 1024 = 703 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 321 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_144_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_61_of_ten_le_run_145 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 145) :
    b (j + k) % 1024 = 61 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 963 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_145_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_183_of_ten_le_run_146 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 146) :
    b (j + k) % 1024 = 183 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 841 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_146_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_549_of_ten_le_run_147 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 147) :
    b (j + k) % 1024 = 549 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 475 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_147_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_623_of_ten_le_run_148 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 148) :
    b (j + k) % 1024 = 623 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 401 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_148_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_845_of_ten_le_run_149 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 149) :
    b (j + k) % 1024 = 845 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 179 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_149_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_487_of_ten_le_run_150 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 150) :
    b (j + k) % 1024 = 487 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 537 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_150_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_437_of_ten_le_run_151 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 151) :
    b (j + k) % 1024 = 437 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 587 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_151_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_287_of_ten_le_run_152 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 152) :
    b (j + k) % 1024 = 287 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 737 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_152_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_861_of_ten_le_run_153 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 153) :
    b (j + k) % 1024 = 861 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 163 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_153_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_535_of_ten_le_run_154 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 154) :
    b (j + k) % 1024 = 535 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 489 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_154_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_581_of_ten_le_run_155 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 155) :
    b (j + k) % 1024 = 581 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 443 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_155_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_719_of_ten_le_run_156 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 156) :
    b (j + k) % 1024 = 719 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 305 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_156_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_109_of_ten_le_run_157 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 157) :
    b (j + k) % 1024 = 109 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 915 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_157_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_327_of_ten_le_run_158 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 158) :
    b (j + k) % 1024 = 327 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 697 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_158_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_981_of_ten_le_run_159 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 159) :
    b (j + k) % 1024 = 981 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 43 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_159_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_895_of_ten_le_run_160 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 160) :
    b (j + k) % 1024 = 895 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 129 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_160_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_637_of_ten_le_run_161 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 161) :
    b (j + k) % 1024 = 637 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 387 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_161_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_887_of_ten_le_run_162 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 162) :
    b (j + k) % 1024 = 887 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 137 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_162_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_613_of_ten_le_run_163 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 163) :
    b (j + k) % 1024 = 613 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 411 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_163_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_815_of_ten_le_run_164 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 164) :
    b (j + k) % 1024 = 815 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 209 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_164_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_397_of_ten_le_run_165 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 165) :
    b (j + k) % 1024 = 397 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 627 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_165_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_167_of_ten_le_run_166 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 166) :
    b (j + k) % 1024 = 167 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 857 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_166_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_501_of_ten_le_run_167 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 167) :
    b (j + k) % 1024 = 501 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 523 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_167_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_479_of_ten_le_run_168 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 168) :
    b (j + k) % 1024 = 479 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 545 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_168_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_413_of_ten_le_run_169 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 169) :
    b (j + k) % 1024 = 413 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 611 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_169_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_215_of_ten_le_run_170 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 170) :
    b (j + k) % 1024 = 215 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 809 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_170_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_645_of_ten_le_run_171 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 171) :
    b (j + k) % 1024 = 645 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 379 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_171_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_911_of_ten_le_run_172 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 172) :
    b (j + k) % 1024 = 911 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 113 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_172_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_685_of_ten_le_run_173 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 173) :
    b (j + k) % 1024 = 685 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 339 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_173_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_7_of_ten_le_run_174 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 174) :
    b (j + k) % 1024 = 7 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 1017 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_174_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_21_of_ten_le_run_175 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 175) :
    b (j + k) % 1024 = 21 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 1003 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_175_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_63_of_ten_le_run_176 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 176) :
    b (j + k) % 1024 = 63 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 961 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_176_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_189_of_ten_le_run_177 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 177) :
    b (j + k) % 1024 = 189 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 835 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_177_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_567_of_ten_le_run_178 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 178) :
    b (j + k) % 1024 = 567 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 457 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_178_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_677_of_ten_le_run_179 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 179) :
    b (j + k) % 1024 = 677 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 347 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_179_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_1007_of_ten_le_run_180 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 180) :
    b (j + k) % 1024 = 1007 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 17 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_180_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_973_of_ten_le_run_181 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 181) :
    b (j + k) % 1024 = 973 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 51 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_181_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_871_of_ten_le_run_182 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 182) :
    b (j + k) % 1024 = 871 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 153 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_182_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_565_of_ten_le_run_183 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 183) :
    b (j + k) % 1024 = 565 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 459 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_183_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_671_of_ten_le_run_184 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 184) :
    b (j + k) % 1024 = 671 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 353 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_184_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_989_of_ten_le_run_185 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 185) :
    b (j + k) % 1024 = 989 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 35 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_185_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_919_of_ten_le_run_186 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 186) :
    b (j + k) % 1024 = 919 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 105 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_186_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_709_of_ten_le_run_187 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 187) :
    b (j + k) % 1024 = 709 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 315 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_187_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_79_of_ten_le_run_188 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 188) :
    b (j + k) % 1024 = 79 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 945 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_188_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_237_of_ten_le_run_189 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 189) :
    b (j + k) % 1024 = 237 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 787 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_189_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_711_of_ten_le_run_190 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 190) :
    b (j + k) % 1024 = 711 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 313 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_190_mod_one_thousand_twenty_four m
  omega

theorem b_mod_one_thousand_twenty_four_eq_85_of_ten_le_run_191 {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 10 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 256 * m + 191) :
    b (j + k) % 1024 = 85 := by
  have h1 := size_mod_one_thousand_twenty_four_of_ten_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 1024 = 939 := by
    rw [hm]
    exact pow_three_two_hundred_fifty_six_mul_add_191_mod_one_thousand_twenty_four m
  omega

end Collatz.Community.Ledger.HPeelBMod1024C
