import Mathlib
import Collatz.Community.Ledger.HPeelRunConverse

/- Equality characterization companion for HPeelRunConverse (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelRunEq

open Collatz.Community.Ledger.HPeelRecurrence
open Collatz.Community.Ledger.HPeelBounds
open Collatz.Community.Ledger.HPeelRunConverse

theorem g_run_eq_one_of_h_eq {b g : ℕ → ℕ}
    (hb : ∀ i, Odd (b i))
    (hg1 : ∀ i, 1 ≤ g (i + 1))
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i) :
    ∀ (j k : ℕ), h b (j + k) = h b j + k →
      ∀ i, i < k → g (j + i + 1) = 1 := by
  intro j k
  induction k generalizing j with
  | zero =>
    intro _ i hi
    exact (Nat.not_lt_zero i hi).elim
  | succ k ih =>
    intro heq i hi
    have hpos : 1 ≤ h b j := h_pos_of_odd (hb j)
    have hle_k : h b (j + k) ≤ h b j + k :=
      h_le_add (j := j) hg1 hpeel k
    have hstep_le : h b (j + k + 1) ≤ 1 + h b (j + k) :=
      h_succ_le (j := j + k) (hg1 (j + k)) (hpeel (j + k))
    have hidx : j + (k + 1) = j + k + 1 := by omega
    rw [hidx] at heq
    have heq_k : h b (j + k) = h b j + k := by omega
    by_cases hik : i = k
    · rw [hik]
      by_contra hcon
      have hg2 : 2 ≤ g (j + k + 1) := by
        have h1g := hg1 (j + k)
        omega
      have h1 : h b (j + k + 1) = 1 :=
        h_succ_eq_one_of_g_ge_two (j := j + k) (hpeel (j + k)) hg2
      omega
    · exact ih j heq_k i (by omega)


end Collatz.Community.Ledger.HPeelRunEq
