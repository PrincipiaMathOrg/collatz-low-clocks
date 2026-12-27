import Mathlib
import Collatz.Community.Ledger.HPeelPowMod16

/- B mod-16 companion (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBMod16

open Collatz.Community.Ledger.HPeelMod16
open Collatz.Community.Ledger.HPeelPowMod16

theorem b_mod_sixteen_eq_fifteen_of_four_le_run_zero {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 4 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 4 * m) :
    b (j + k) % 16 = 15 := by
  have h1 := size_mod_sixteen_of_four_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 16 = 1 := by
    rw [hm]
    exact pow_three_four_mul_mod_sixteen m
  omega

theorem b_mod_sixteen_eq_thirteen_of_four_le_run_one {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 4 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 4 * m + 1) :
    b (j + k) % 16 = 13 := by
  have h1 := size_mod_sixteen_of_four_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 16 = 3 := by
    rw [hm]
    exact pow_three_four_mul_add_one_mod_sixteen m
  omega

theorem b_mod_sixteen_eq_seven_of_four_le_run_two {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 4 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 4 * m + 2) :
    b (j + k) % 16 = 7 := by
  have h1 := size_mod_sixteen_of_four_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 16 = 9 := by
    rw [hm]
    exact pow_three_four_mul_add_two_mod_sixteen m
  omega

theorem b_mod_sixteen_eq_five_of_four_le_run_three {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 4 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 4 * m + 3) :
    b (j + k) % 16 = 5 := by
  have h1 := size_mod_sixteen_of_four_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 16 = 11 := by
    rw [hm]
    exact pow_three_four_mul_add_three_mod_sixteen m
  omega

end Collatz.Community.Ledger.HPeelBMod16
