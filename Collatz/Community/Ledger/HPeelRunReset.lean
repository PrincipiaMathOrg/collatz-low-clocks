import Mathlib
import Collatz.Community.Ledger.HPeelRunEq

/- Reset characterization companion for HPeelRunConverse/HPeelRunEq (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelRunReset

open Collatz.Community.Ledger.HPeelRecurrence
open Collatz.Community.Ledger.HPeelBounds
open Collatz.Community.Ledger.HPeelRunConverse
open Collatz.Community.Ledger.HPeelRunEq

theorem h_le_of_exists_reset {b g : ℕ → ℕ} {j k i : ℕ}
    (hg1 : ∀ t, 1 ≤ g (t + 1))
    (hpeel : ∀ t, b (t + 1) + 3 ^ t = 2 ^ g (t + 1) * b t)
    (hi : i < k) (hg2 : 2 ≤ g (j + i + 1)) :
    h b (j + k) ≤ k - i := by
  have h1 : h b (j + i + 1) = 1 :=
    h_succ_eq_one_of_g_ge_two (j := j + i) (hpeel (j + i)) hg2
  have hle : h b ((j + i + 1) + (k - i - 1)) ≤
      h b (j + i + 1) + (k - i - 1) :=
    h_le_add (j := j + i + 1) hg1 hpeel (k - i - 1)
  have hidx : (j + i + 1) + (k - i - 1) = j + k := by omega
  rw [hidx, h1] at hle
  omega

theorem h_lt_of_exists_reset {b g : ℕ → ℕ} {j k : ℕ}
    (hb : ∀ t, Odd (b t))
    (hg1 : ∀ t, 1 ≤ g (t + 1))
    (hpeel : ∀ t, b (t + 1) + 3 ^ t = 2 ^ g (t + 1) * b t)
    (hreset : ∃ i, i < k ∧ 2 ≤ g (j + i + 1)) :
    h b (j + k) < h b j + k := by
  obtain ⟨i, hi, hg2⟩ := hreset
  have hle := h_le_of_exists_reset hg1 hpeel hi hg2
  have hpos : 1 ≤ h b j := h_pos_of_odd (hb j)
  omega

theorem exists_reset_iff_h_lt {b g : ℕ → ℕ} {j k : ℕ}
    (hb : ∀ t, Odd (b t))
    (hg1 : ∀ t, 1 ≤ g (t + 1))
    (hpeel : ∀ t, b (t + 1) + 3 ^ t = 2 ^ g (t + 1) * b t) :
    (∃ i, i < k ∧ 2 ≤ g (j + i + 1)) ↔ h b (j + k) < h b j + k := by
  constructor
  · intro hreset
    exact h_lt_of_exists_reset hb hg1 hpeel hreset
  · intro hlt
    exact exists_reset_of_h_lt hg1 hpeel hlt

end Collatz.Community.Ledger.HPeelRunReset
