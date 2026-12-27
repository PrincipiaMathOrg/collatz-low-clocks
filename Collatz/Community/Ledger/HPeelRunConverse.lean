import Mathlib
import Collatz.Community.Ledger.HPeelRun

/- Run-length companion for HPeelRecurrence/HPeelBounds (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelRunConverse

open Collatz.Community.Ledger.HPeelRecurrence
open Collatz.Community.Ledger.HPeelBounds

theorem h_run_eq_of_g_eq_one_lt {b g : ℕ → ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i) :
    ∀ (j k : ℕ), (∀ i, i < k → g (j + i + 1) = 1) →
      h b (j + k) = h b j + k := by
  intro j k
  induction k generalizing j with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hg
    have hstep : h b (j + 1) = 1 + h b j :=
      h_succ_of_g_eq_one (hpeel j) (hg 0 (by omega))
    have hrest : h b (j + 1 + k) = h b (j + 1) + k := by
      apply ih
      intro i hi
      have := hg (i + 1) (by omega)
      have hidx : j + (i + 1) + 1 = j + 1 + i + 1 := by omega
      rw [hidx] at this
      exact this
    have hidx : j + (k + 1) = j + 1 + k := by omega
    rw [hidx, hrest, hstep]
    omega

theorem exists_reset_of_h_lt {b g : ℕ → ℕ} {j k : ℕ}
    (hg1 : ∀ i, 1 ≤ g (i + 1))
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hlt : h b (j + k) < h b j + k) :
    ∃ i, i < k ∧ 2 ≤ g (j + i + 1) := by
  by_contra hcon
  push Not at hcon
  have hg : ∀ i, i < k → g (j + i + 1) = 1 := by
    intro i hi
    have h1 := hg1 (j + i)
    have h2 := hcon i hi
    omega
  have heq := h_run_eq_of_g_eq_one_lt hpeel j k hg
  omega

end Collatz.Community.Ledger.HPeelRunConverse
