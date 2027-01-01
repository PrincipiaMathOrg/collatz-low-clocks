import Mathlib
import Collatz.Community.Ledger.HPeelDiv

/- HPeelMod256 companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelMod256

open Collatz.Community.Ledger.HPeelSize
open Collatz.Community.Ledger.HPeelDiv

theorem two_hundred_fifty_six_dvd_size_of_eight_le_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    256 ∣ b (j + k) + 3 ^ (j + k) := by
  obtain ⟨c, hc⟩ := pow_two_dvd_size_of_g_eq_one_run hpeel hg
  obtain ⟨m, hm⟩ : ∃ m, k = m + 8 := ⟨k - 8, (Nat.sub_add_cancel hk).symm⟩
  refine ⟨2 ^ m * c, ?_⟩
  rw [hc, hm]
  ring

theorem size_mod_two_hundred_fifty_six_of_eight_le_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 8 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    (b (j + k) + 3 ^ (j + k)) % 256 = 0 :=
  Nat.mod_eq_zero_of_dvd (two_hundred_fifty_six_dvd_size_of_eight_le_run hk hpeel hg)

end Collatz.Community.Ledger.HPeelMod256
