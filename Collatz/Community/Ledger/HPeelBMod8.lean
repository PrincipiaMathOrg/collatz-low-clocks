import Mathlib
import Collatz.Community.Ledger.HPeelPowMod8

/- B mod-8 companion (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBMod8

open Collatz.Community.Ledger.HPeelMod8
open Collatz.Community.Ledger.HPeelPowMod8

theorem b_mod_eight_eq_seven_of_three_le_run_even {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 3 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 2 * m) :
    b (j + k) % 8 = 7 := by
  have h1 := size_mod_eight_of_three_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 8 = 1 := by
    rw [hm]
    exact pow_three_two_mul_mod_eight m
  omega

theorem b_mod_eight_eq_five_of_three_le_run_odd {b g : ℕ → ℕ} {j k m : ℕ}
    (hk : 3 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1)
    (hm : j + k = 2 * m + 1) :
    b (j + k) % 8 = 5 := by
  have h1 := size_mod_eight_of_three_le_run hk hpeel hg
  have h2 : (3 ^ (j + k)) % 8 = 3 := by
    rw [hm]
    exact pow_three_two_mul_add_one_mod_eight m
  omega

end Collatz.Community.Ledger.HPeelBMod8
