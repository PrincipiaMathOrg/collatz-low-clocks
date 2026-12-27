import Mathlib
import Collatz.Community.Ledger.HPeelOdd

/- Positivity companion for HPeelOdd (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBPos

open Collatz.Community.Ledger.HPeelOdd

theorem one_le_b_add_of_pos_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 0 < k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    1 ≤ b (j + k) := by
  obtain ⟨m, hm⟩ := odd_b_add_of_pos_run hk hpeel hg
  rw [hm]
  exact Nat.le_add_left 1 (2 * m)

theorem b_add_ne_zero_of_pos_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 0 < k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    b (j + k) ≠ 0 :=
  Nat.pos_iff_ne_zero.mp (one_le_b_add_of_pos_run hk hpeel hg)

end Collatz.Community.Ledger.HPeelBPos
