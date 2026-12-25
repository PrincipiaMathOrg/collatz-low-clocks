import Mathlib
import Collatz.Community.Ledger.HPeelBounds

/- Run-length companion for HPeelRecurrence/HPeelBounds (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelRun

open Collatz.Community.Ledger.HPeelRecurrence
open Collatz.Community.Ledger.HPeelBounds

theorem h_run_eq_of_g_eq_one {b g : ℕ → ℕ} {j : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    ∀ k, h b (j + k) = h b j + k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : h b (j + k + 1) = 1 + h b (j + k) :=
      h_succ_of_g_eq_one (hpeel (j + k)) (hg k)
    have hidx : j + (k + 1) = j + k + 1 := by omega
    rw [hidx, hstep, ih]
    omega

theorem h_run_ge_of_g_eq_one {b g : ℕ → ℕ} {j : ℕ}
    (hb : Odd (b j))
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) (k : ℕ) :
    k + 1 ≤ h b (j + k) := by
  rw [h_run_eq_of_g_eq_one hpeel hg k]
  have hpos : 1 ≤ h b j := h_pos_of_odd hb
  omega

theorem h_le_of_reset {b g : ℕ → ℕ} {j : ℕ}
    (hg1 : ∀ i, 1 ≤ g (i + 1))
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hreset : 2 ≤ g (j + 1)) (k : ℕ) :
    h b (j + 1 + k) ≤ 1 + k := by
  have h1 : h b (j + 1) = 1 := h_succ_eq_one_of_g_ge_two (hpeel j) hreset
  have hle : h b (j + 1 + k) ≤ h b (j + 1) + k := h_le_add hg1 hpeel k
  omega

theorem h_eq_one_of_last_reset {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hreset : 2 ≤ g (j + k + 1)) :
    h b (j + k + 1) = 1 :=
  h_succ_eq_one_of_g_ge_two (hpeel (j + k)) hreset

end Collatz.Community.Ledger.HPeelRun
