import Mathlib
import Collatz.Community.Ledger.HPeelBounds

/- Size companion for HPeelRecurrence/HPeelBounds (lean-f, prep only,
   do-not-submit until HPeelRun lands). Abstract peel only;
   absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelSize

open Collatz.Community.Ledger.HPeelRecurrence

theorem size_eq_of_g_eq_one_run {b g : ℕ → ℕ} {j : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    ∀ k, b (j + k) + 3 ^ (j + k) = 2 ^ k * (b j + 3 ^ j) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := hpeel (j + k)
    rw [hg k] at hp
    simp at hp
    have hidx : j + (k + 1) = j + k + 1 := by omega
    rw [hidx]
    have h3 : (3 : ℕ) ^ (j + k + 1) = 3 ^ (j + k) + 2 * 3 ^ (j + k) := by ring
    have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h3, h2]
    have hdist : 2 * 2 ^ k * (b j + 3 ^ j) = 2 * (2 ^ k * (b j + 3 ^ j)) := by ring
    rw [hdist]
    omega


end Collatz.Community.Ledger.HPeelSize
