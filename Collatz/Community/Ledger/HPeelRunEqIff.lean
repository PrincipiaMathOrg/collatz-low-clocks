import Mathlib
import Collatz.Community.Ledger.HPeelRunEq

/- Corollary/iff companion for HPeelRunEq (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelRunEqIff

open Collatz.Community.Ledger.HPeelRecurrence
open Collatz.Community.Ledger.HPeelRunConverse
open Collatz.Community.Ledger.HPeelRunEq

theorem g_eq_one_of_h_succ_eq {b g : ℕ → ℕ} {j : ℕ}
    (hb : ∀ i, Odd (b i))
    (hg1 : ∀ i, 1 ≤ g (i + 1))
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (heq : h b (j + 1) = h b j + 1) :
    g (j + 1) = 1 := by
  have hrun := g_run_eq_one_of_h_eq hb hg1 hpeel j 1 heq 0 (by omega)
  simpa using hrun

theorem h_eq_iff_g_run_eq_one {b g : ℕ → ℕ} {j k : ℕ}
    (hb : ∀ i, Odd (b i))
    (hg1 : ∀ i, 1 ≤ g (i + 1))
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i) :
    h b (j + k) = h b j + k ↔
      ∀ i, i < k → g (j + i + 1) = 1 := by
  constructor
  · intro heq
    exact g_run_eq_one_of_h_eq hb hg1 hpeel j k heq
  · intro hg
    exact h_run_eq_of_g_eq_one_lt hpeel j k hg

end Collatz.Community.Ledger.HPeelRunEqIff
