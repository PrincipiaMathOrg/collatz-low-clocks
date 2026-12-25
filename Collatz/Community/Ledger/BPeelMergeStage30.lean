import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage27

/-! [lean-i] lean-d9e43b7b3385 stage30 BACKUP do-not-submit until
stage27 landed: mod243 peel preservation for the run-boundary
consumer: for i >= 5 the peel sum b + 3^i keeps the mod243 class
of b; dyadic division preserves mod243 nonvanishing. Abstract
only; which b values occur and Gamma are NOT established.
mu0.525 paper+finite NOT Lean. -/

namespace CollatzConjecture.BPeelMergeStage30

theorem peel_sum_mod243 {b i : ℕ} (hi : 5 ≤ i) :
    (b + 3 ^ i) % 243 = b % 243 := by
  have h243 : 243 ∣ 3 ^ i := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 5 := ⟨i - 5, by omega⟩
    exact ⟨3 ^ j, by ring⟩
  omega

theorem mod243_ne_zero_of_dyadic {m b k : ℕ}
    (h : m = 2 ^ k * b) (hm : m % 243 ≠ 0) : b % 243 ≠ 0 := by
  intro hb
  apply hm
  have h243 : 243 ∣ b := Nat.dvd_of_mod_eq_zero hb
  obtain ⟨c, hc⟩ := h243
  have hmul : m = 243 * (2 ^ k * c) := by rw [h, hc]; ring
  rw [hmul]; omega

theorem peel_sum_mod243_ne_zero {b i : ℕ} (hi : 5 ≤ i)
    (hb : b % 243 ≠ 0) : (b + 3 ^ i) % 243 ≠ 0 := by
  rw [peel_sum_mod243 hi]; exact hb

end CollatzConjecture.BPeelMergeStage30
