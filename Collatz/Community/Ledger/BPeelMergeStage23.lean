import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage20

/-! [lean-i] lean-d9e43b7b3385 stage23 BACKUP do-not-submit until
stage20 landed: mod27 peel preservation for the run-boundary
consumer: for i >= 3 the peel sum b + 3^i keeps the mod27 class
of b; dyadic division preserves mod27 nonvanishing. Abstract
only; which b values occur and Gamma are NOT established.
mu0.525 paper+finite NOT Lean. -/

namespace CollatzConjecture.BPeelMergeStage23

theorem peel_sum_mod27 {b i : ℕ} (hi : 3 ≤ i) :
    (b + 3 ^ i) % 27 = b % 27 := by
  have h27 : 27 ∣ 3 ^ i := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    exact ⟨3 ^ j, by ring⟩
  omega

theorem mod27_ne_zero_of_dyadic {m b k : ℕ}
    (h : m = 2 ^ k * b) (hm : m % 27 ≠ 0) : b % 27 ≠ 0 := by
  intro hb
  apply hm
  have h27 : 27 ∣ b := Nat.dvd_of_mod_eq_zero hb
  obtain ⟨c, hc⟩ := h27
  have hmul : m = 27 * (2 ^ k * c) := by rw [h, hc]; ring
  rw [hmul]; omega

theorem peel_sum_mod27_ne_zero {b i : ℕ} (hi : 3 ≤ i)
    (hb : b % 27 ≠ 0) : (b + 3 ^ i) % 27 ≠ 0 := by
  rw [peel_sum_mod27 hi]; exact hb

end CollatzConjecture.BPeelMergeStage23
