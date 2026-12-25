import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage23

/-! [lean-i] lean-d9e43b7b3385 stage27 BACKUP do-not-submit until
stage23 landed: mod81 peel preservation for the run-boundary
consumer: for i >= 4 the peel sum b + 3^i keeps the mod81 class
of b; dyadic division preserves mod81 nonvanishing. Abstract
only; which b values occur and Gamma are NOT established.
mu0.525 paper+finite NOT Lean. -/

namespace CollatzConjecture.BPeelMergeStage27

theorem peel_sum_mod81 {b i : ℕ} (hi : 4 ≤ i) :
    (b + 3 ^ i) % 81 = b % 81 := by
  have h81 : 81 ∣ 3 ^ i := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by omega⟩
    exact ⟨3 ^ j, by ring⟩
  omega

theorem mod81_ne_zero_of_dyadic {m b k : ℕ}
    (h : m = 2 ^ k * b) (hm : m % 81 ≠ 0) : b % 81 ≠ 0 := by
  intro hb
  apply hm
  have h81 : 81 ∣ b := Nat.dvd_of_mod_eq_zero hb
  obtain ⟨c, hc⟩ := h81
  have hmul : m = 81 * (2 ^ k * c) := by rw [h, hc]; ring
  rw [hmul]; omega

theorem peel_sum_mod81_ne_zero {b i : ℕ} (hi : 4 ≤ i)
    (hb : b % 81 ≠ 0) : (b + 3 ^ i) % 81 ≠ 0 := by
  rw [peel_sum_mod81 hi]; exact hb

end CollatzConjecture.BPeelMergeStage27
