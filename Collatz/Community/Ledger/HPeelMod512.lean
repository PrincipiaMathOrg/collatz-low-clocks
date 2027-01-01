import Mathlib
import Collatz.Community.Ledger.HPeelDiv

/- HPeelMod512 companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelMod512

open Collatz.Community.Ledger.HPeelSize
open Collatz.Community.Ledger.HPeelDiv

theorem five_hundred_twelve_dvd_size_of_nine_le_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    512 ∣ b (j + k) + 3 ^ (j + k) := by
  obtain ⟨c, hc⟩ := pow_two_dvd_size_of_g_eq_one_run hpeel hg
  obtain ⟨m, hm⟩ : ∃ m, k = m + 9 := ⟨k - 9, (Nat.sub_add_cancel hk).symm⟩
  refine ⟨2 ^ m * c, ?_⟩
  rw [hc, hm]
  ring

theorem size_mod_five_hundred_twelve_of_nine_le_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 9 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    (b (j + k) + 3 ^ (j + k)) % 512 = 0 :=
  Nat.mod_eq_zero_of_dvd (five_hundred_twelve_dvd_size_of_nine_le_run hk hpeel hg)

end Collatz.Community.Ledger.HPeelMod512
