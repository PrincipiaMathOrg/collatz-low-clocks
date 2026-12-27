import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage19

/-! [lean-i] lean-d9e43b7b3385 stage20 BACKUP do-not-submit until
stage19 landed: parity and mod9 peel preservation for the
run-boundary consumer: b 0 odd gives val1 even, b 0 even gives
val1 odd; for i >= 2 the peel sum b + 3^i keeps the mod9 class
of b; dyadic division preserves mod9 nonvanishing. Abstract
only; which b values occur and Gamma are NOT established.
mu0.52 paper+finite NOT Lean; mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage20

theorem val1_even_of_b0_odd {b : ℕ → ℕ} (h : Odd (b 0)) :
    Even (1 + 3 * b 0) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨2 + 3 * t, by omega⟩

theorem val1_odd_of_b0_even {b : ℕ → ℕ} (h : Even (b 0)) :
    Odd (1 + 3 * b 0) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨3 * t, by omega⟩

theorem peel_sum_mod9 {b i : ℕ} (hi : 2 ≤ i) :
    (b + 3 ^ i) % 9 = b % 9 := by
  have h9 : 9 ∣ 3 ^ i := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    exact ⟨3 ^ j, by ring⟩
  omega

theorem mod9_ne_zero_of_dyadic {m b k : ℕ}
    (h : m = 2 ^ k * b) (hm : m % 9 ≠ 0) : b % 9 ≠ 0 := by
  intro hb
  apply hm
  have h9 : 9 ∣ b := Nat.dvd_of_mod_eq_zero hb
  obtain ⟨c, hc⟩ := h9
  have hmul : m = 9 * (2 ^ k * c) := by rw [h, hc]; ring
  rw [hmul]; omega

end CollatzConjecture.BPeelMergeStage20
