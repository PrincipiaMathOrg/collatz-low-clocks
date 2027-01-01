import Mathlib
import Collatz.Community.Ledger.HPeelGap
import Collatz.Community.Ledger.HPeelParity

/- Oddness companion for HPeelParity (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelOdd

open Collatz.Community.Ledger.HPeelParity

theorem odd_b_add_of_pos_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 0 < k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    Odd (b (j + k)) := by
  obtain ⟨r, hr⟩ := even_size_of_pos_run hk hpeel hg
  obtain ⟨s, hs⟩ := odd_pow_three_add (j + k)
  exact ⟨r - s - 1, by omega⟩

theorem not_even_b_add_of_pos_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 0 < k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    ¬ Even (b (j + k)) := by
  exact Nat.not_even_iff_odd.mpr (odd_b_add_of_pos_run hk hpeel hg)

theorem b_add_mod_two_of_pos_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 0 < k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    b (j + k) % 2 = 1 := by
  obtain ⟨m, hm⟩ := odd_b_add_of_pos_run hk hpeel hg
  omega

end Collatz.Community.Ledger.HPeelOdd
