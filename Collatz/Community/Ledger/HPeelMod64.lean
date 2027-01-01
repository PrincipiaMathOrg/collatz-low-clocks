import Mathlib
import Collatz.Community.Ledger.HPeelDiv

/- Mod-64 companion for HPeelDiv (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelMod64

open Collatz.Community.Ledger.HPeelSize
open Collatz.Community.Ledger.HPeelDiv

theorem sixty_four_dvd_size_of_six_le_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    64 ∣ b (j + k) + 3 ^ (j + k) := by
  obtain ⟨c, hc⟩ := pow_two_dvd_size_of_g_eq_one_run hpeel hg
  obtain ⟨m, hm⟩ : ∃ m, k = m + 6 := ⟨k - 6, (Nat.sub_add_cancel hk).symm⟩
  refine ⟨2 ^ m * c, ?_⟩
  rw [hc, hm]
  ring

theorem size_mod_sixty_four_of_six_le_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 6 ≤ k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    (b (j + k) + 3 ^ (j + k)) % 64 = 0 :=
  Nat.mod_eq_zero_of_dvd (sixty_four_dvd_size_of_six_le_run hk hpeel hg)

end Collatz.Community.Ledger.HPeelMod64
