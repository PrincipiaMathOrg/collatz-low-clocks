import Mathlib
import Collatz.Community.Ledger.HPeelPowMod64

/- B mod-64 companion (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBMod64

open Collatz.Community.Ledger.HPeelMod64
open Collatz.Community.Ledger.HPeelPowMod64

theorem b_mod_sixty_four_eq_63_of_six_le_run_zero {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m) :
    b (j + k) % 64 = 63 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 1 := by
    rw [hm]
    exact pow_three_sixteen_mul_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_61_of_six_le_run_one {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 1) :
    b (j + k) % 64 = 61 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 3 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_one_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_55_of_six_le_run_two {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 2) :
    b (j + k) % 64 = 55 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 9 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_two_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_37_of_six_le_run_three {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 3) :
    b (j + k) % 64 = 37 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 27 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_three_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_47_of_six_le_run_four {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 4) :
    b (j + k) % 64 = 47 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 17 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_four_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_13_of_six_le_run_five {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 5) :
    b (j + k) % 64 = 13 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 51 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_five_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_39_of_six_le_run_six {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 6) :
    b (j + k) % 64 = 39 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 25 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_six_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_53_of_six_le_run_seven {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 7) :
    b (j + k) % 64 = 53 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 11 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_seven_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_31_of_six_le_run_eight {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 8) :
    b (j + k) % 64 = 31 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 33 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_eight_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_29_of_six_le_run_nine {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 9) :
    b (j + k) % 64 = 29 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 35 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_nine_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_23_of_six_le_run_ten {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 10) :
    b (j + k) % 64 = 23 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 41 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_ten_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_5_of_six_le_run_eleven {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 11) :
    b (j + k) % 64 = 5 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 59 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_eleven_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_15_of_six_le_run_twelve {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 12) :
    b (j + k) % 64 = 15 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 49 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_twelve_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_45_of_six_le_run_thirteen {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 13) :
    b (j + k) % 64 = 45 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 19 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_thirteen_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_7_of_six_le_run_fourteen {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 14) :
    b (j + k) % 64 = 7 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 57 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_fourteen_mod_sixty_four m
  omega

theorem b_mod_sixty_four_eq_21_of_six_le_run_fifteen {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 16 * m + 15) :
    b (j + k) % 64 = 21 := by
  have h1 := size_mod_sixty_four_of_six_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 64 = 43 := by
    rw [hm]
    exact pow_three_sixteen_mul_add_fifteen_mod_sixty_four m
  omega

end Collatz.Community.Ledger.HPeelBMod64
