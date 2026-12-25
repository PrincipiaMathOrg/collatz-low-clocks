import Mathlib
import Collatz.Community.Ledger.HPeelRecurrence

/- Companion bounds for HPeelRecurrence (lean-f, do-not-submit until
   HPeelRecurrence lands). Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelBounds

open Collatz.Community.Ledger.HPeelRecurrence

theorem h_pos_of_odd {b : ℕ → ℕ} {i : ℕ} (hb : Odd (b i)) :
    1 ≤ h b i := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨t, ht⟩ : Odd (3 ^ i) := Odd.pow (by norm_num)
  have hsum : b i + 3 ^ i = 2 * (k + t + 1) := by omega
  unfold h
  rw [hsum, v2_two_mul (by omega)]
  omega

theorem h_succ_le {b g : ℕ → ℕ} {j : ℕ}
    (hg1 : 1 ≤ g (j + 1))
    (hpeel : b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j) :
    h b (j + 1) ≤ 1 + h b j := by
  rcases eq_or_lt_of_le hg1 with hg | hg
  · rw [h_succ_of_g_eq_one hpeel hg.symm]
  · rw [h_succ_eq_one_of_g_ge_two hpeel hg]
    omega

theorem h_le_add {b g : ℕ → ℕ} {j : ℕ}
    (hg1 : ∀ i, 1 ≤ g (i + 1))
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i) :
    ∀ k, h b (j + k) ≤ h b j + k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : h b (j + k + 1) ≤ 1 + h b (j + k) :=
      h_succ_le (hg1 (j + k)) (hpeel (j + k))
    have hidx : j + (k + 1) = j + k + 1 := by omega
    rw [hidx]
    omega

theorem g_eq_one_of_h_gt_one {b g : ℕ → ℕ} {j : ℕ}
    (hb : ∀ i, Odd (b i))
    (hg1 : 1 ≤ g (j + 1))
    (hpeel : b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j)
    (hh : 1 < h b (j + 1)) :
    g (j + 1) = 1 := by
  by_contra hcon
  have hg2 : 2 ≤ g (j + 1) := by omega
  rw [h_succ_eq_one_of_g_ge_two hpeel hg2] at hh
  omega

theorem h_succ_eq_one_or_g_eq_one {b g : ℕ → ℕ} {j : ℕ}
    (hg1 : 1 ≤ g (j + 1))
    (hpeel : b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j) :
    h b (j + 1) = 1 ∨ g (j + 1) = 1 := by
  rcases eq_or_lt_of_le hg1 with hg | hg
  · exact Or.inr hg.symm
  · exact Or.inl (h_succ_eq_one_of_g_ge_two hpeel hg)

end Collatz.Community.Ledger.HPeelBounds
