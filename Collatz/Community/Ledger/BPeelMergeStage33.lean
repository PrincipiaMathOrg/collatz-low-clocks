import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage30

/-! [lean-i] lean-d9e43b7b3385 stage33 BACKUP do-not-submit until
stage30 landed: mod729 peel preservation for the run-boundary
consumer: for i >= 6 the peel sum b + 3^i keeps the mod729 class
of b; dyadic division preserves mod729 nonvanishing. Abstract
only; which b values occur and Gamma are NOT established.
mu0.525 paper+finite NOT Lean. -/

namespace CollatzConjecture.BPeelMergeStage33

theorem peel_sum_mod729 {b i : ℕ} (hi : 6 ≤ i) :
    (b + 3 ^ i) % 729 = b % 729 := by
  have h729 : 729 ∣ 3 ^ i := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 6 := ⟨i - 6, by omega⟩
    exact ⟨3 ^ j, by ring⟩
  omega

theorem mod729_ne_zero_of_dyadic {m b k : ℕ}
    (h : m = 2 ^ k * b) (hm : m % 729 ≠ 0) : b % 729 ≠ 0 := by
  intro hb
  apply hm
  have h729 : 729 ∣ b := Nat.dvd_of_mod_eq_zero hb
  obtain ⟨c, hc⟩ := h729
  have hmul : m = 729 * (2 ^ k * c) := by rw [h, hc]; ring
  rw [hmul]; omega

theorem peel_sum_mod729_ne_zero {b i : ℕ} (hi : 6 ≤ i)
    (hb : b % 729 ≠ 0) : (b + 3 ^ i) % 729 ≠ 0 := by
  rw [peel_sum_mod729 hi]; exact hb

end CollatzConjecture.BPeelMergeStage33
