import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage33

/-! [lean-i] lean-d9e43b7b3385 stage36 BACKUP do-not-submit until
stage33 landed: mod2187 peel preservation for the run-boundary
consumer: for i >= 7 the peel sum b + 3^i keeps the mod2187 class
of b; dyadic division preserves mod2187 nonvanishing. Abstract
only; which b values occur and Gamma are NOT established.
mu0.525 paper+finite NOT Lean. -/

namespace CollatzConjecture.BPeelMergeStage36

theorem peel_sum_mod2187 {b i : ℕ} (hi : 7 ≤ i) :
    (b + 3 ^ i) % 2187 = b % 2187 := by
  have h2187 : 2187 ∣ 3 ^ i := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 7 := ⟨i - 7, by omega⟩
    exact ⟨3 ^ j, by ring⟩
  omega

theorem mod2187_ne_zero_of_dyadic {m b k : ℕ}
    (h : m = 2 ^ k * b) (hm : m % 2187 ≠ 0) : b % 2187 ≠ 0 := by
  intro hb
  apply hm
  have h2187 : 2187 ∣ b := Nat.dvd_of_mod_eq_zero hb
  obtain ⟨c, hc⟩ := h2187
  have hmul : m = 2187 * (2 ^ k * c) := by rw [h, hc]; ring
  rw [hmul]; omega

theorem peel_sum_mod2187_ne_zero {b i : ℕ} (hi : 7 ≤ i)
    (hb : b % 2187 ≠ 0) : (b + 3 ^ i) % 2187 ≠ 0 := by
  rw [peel_sum_mod2187 hi]; exact hb

end CollatzConjecture.BPeelMergeStage36
