import Mathlib
import Collatz.Community.Ledger.HPeelPow

/- Parity companion for HPeelSize (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelParity

open Collatz.Community.Ledger.HPeelSize

theorem even_size_of_pos_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 0 < k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    Even (b (j + k) + 3 ^ (j + k)) := by
  rw [size_eq_of_g_eq_one_run hpeel hg k]
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [hm]
  have h2 : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by ring
  rw [h2]
  exact ⟨2 ^ m * (b j + 3 ^ j), by ring⟩

theorem two_dvd_size_of_pos_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 0 < k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    2 ∣ b (j + k) + 3 ^ (j + k) := by
  obtain ⟨r, hr⟩ := even_size_of_pos_run hk hpeel hg
  exact ⟨r, by rw [hr]; ring⟩

theorem odd_pow_three_add (n : ℕ) : Odd (3 ^ n) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨3 * m + 1, by rw [pow_succ, hm]; ring⟩

theorem size_mod_two_of_pos_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 0 < k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    (b (j + k) + 3 ^ (j + k)) % 2 = 0 := by
  exact Nat.mod_eq_zero_of_dvd (two_dvd_size_of_pos_run hk hpeel hg)

end Collatz.Community.Ledger.HPeelParity
