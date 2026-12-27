import Mathlib
import Collatz.Community.Ledger.HPeelPowMod32

/- B mod-32 companion (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBMod32

open Collatz.Community.Ledger.HPeelMod32
open Collatz.Community.Ledger.HPeelPowMod32

theorem b_mod_thirty_two_eq_31_of_five_le_run_zero {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 5 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 8 * m) :
    b (j + k) % 32 = 31 := by
  have h1 := size_mod_thirty_two_of_five_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 32 = 1 := by
    rw [hm]
    exact pow_three_eight_mul_mod_thirty_two m
  omega

theorem b_mod_thirty_two_eq_29_of_five_le_run_one {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 5 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 8 * m + 1) :
    b (j + k) % 32 = 29 := by
  have h1 := size_mod_thirty_two_of_five_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 32 = 3 := by
    rw [hm]
    exact pow_three_eight_mul_add_one_mod_thirty_two m
  omega

theorem b_mod_thirty_two_eq_23_of_five_le_run_two {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 5 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 8 * m + 2) :
    b (j + k) % 32 = 23 := by
  have h1 := size_mod_thirty_two_of_five_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 32 = 9 := by
    rw [hm]
    exact pow_three_eight_mul_add_two_mod_thirty_two m
  omega

theorem b_mod_thirty_two_eq_5_of_five_le_run_three {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 5 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 8 * m + 3) :
    b (j + k) % 32 = 5 := by
  have h1 := size_mod_thirty_two_of_five_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 32 = 27 := by
    rw [hm]
    exact pow_three_eight_mul_add_three_mod_thirty_two m
  omega

theorem b_mod_thirty_two_eq_15_of_five_le_run_four {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 5 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 8 * m + 4) :
    b (j + k) % 32 = 15 := by
  have h1 := size_mod_thirty_two_of_five_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 32 = 17 := by
    rw [hm]
    exact pow_three_eight_mul_add_four_mod_thirty_two m
  omega

theorem b_mod_thirty_two_eq_13_of_five_le_run_five {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 5 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 8 * m + 5) :
    b (j + k) % 32 = 13 := by
  have h1 := size_mod_thirty_two_of_five_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 32 = 19 := by
    rw [hm]
    exact pow_three_eight_mul_add_five_mod_thirty_two m
  omega

theorem b_mod_thirty_two_eq_7_of_five_le_run_six {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 5 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 8 * m + 6) :
    b (j + k) % 32 = 7 := by
  have h1 := size_mod_thirty_two_of_five_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 32 = 25 := by
    rw [hm]
    exact pow_three_eight_mul_add_six_mod_thirty_two m
  omega

theorem b_mod_thirty_two_eq_21_of_five_le_run_seven {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 5 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 8 * m + 7) :
    b (j + k) % 32 = 21 := by
  have h1 := size_mod_thirty_two_of_five_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 32 = 11 := by
    rw [hm]
    exact pow_three_eight_mul_add_seven_mod_thirty_two m
  omega

end Collatz.Community.Ledger.HPeelBMod32
