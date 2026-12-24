import Mathlib
import Collatz.Community.Ledger.HPeelPowMod4

/- B mod-4 companion (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBMod4

open Collatz.Community.Ledger.HPeelMod4
open Collatz.Community.Ledger.HPeelPowMod4

theorem b_mod_four_eq_three_of_two_le_run_even {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 2 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 2 * m) :
    b (j + k) % 4 = 3 := by
  have h1 := size_mod_four_of_two_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 4 = 1 := by
    rw [hm]
    exact pow_three_two_mul_mod_four m
  omega

theorem b_mod_four_eq_one_of_two_le_run_odd {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 2 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 2 * m + 1) :
    b (j + k) % 4 = 1 := by
  have h1 := size_mod_four_of_two_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 4 = 3 := by
    rw [hm]
    exact pow_three_two_mul_add_one_mod_four m
  omega

end Collatz.Community.Ledger.HPeelBMod4
