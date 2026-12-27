import Mathlib
import Collatz.Community.Ledger.HPeelDiv

/- Mod-8 companion for HPeelDiv (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelMod8

open Collatz.Community.Ledger.HPeelSize
open Collatz.Community.Ledger.HPeelDiv

theorem eight_dvd_size_of_three_le_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 3 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    8 ∣ b (j + k) + 3 ^ (j + k) := by
  obtain ⟨c, hc⟩ := pow_two_dvd_size_of_g_eq_one_run hpeel hg
  obtain ⟨m, hm⟩ : ∃ m, k = m + 3 := ⟨k - 3, (Nat.sub_add_cancel hk).symm⟩
  refine ⟨2 ^ m * c, ?_⟩
  rw [hc, hm]
  ring

theorem size_mod_eight_of_three_le_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 3 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    (b (j + k) + 3 ^ (j + k)) % 8 = 0 :=
  Nat.mod_eq_zero_of_dvd (eight_dvd_size_of_three_le_run hk hpeel hg)

end Collatz.Community.Ledger.HPeelMod8
