import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage26

/-! [lean-i] lean-d9e43b7b3385 stage29 BACKUP do-not-submit until
stage26 landed: val1 mod729 classification for the run-boundary
consumer: val1 % 729 = 1 + 3 * (b 0 % 243); in particular 243
does not divide val1 and val1 % 729 != 0. Abstract only; which
b 0 values occur and Gamma are NOT established by this file.
mu0.525 paper+finite NOT Lean. -/

namespace CollatzConjecture.BPeelMergeStage29

theorem val1_mod729 (b : ℕ → ℕ) :
    (1 + 3 * b 0) % 729 = 1 + 3 * (b 0 % 243) := by omega

theorem val1_not_dvd_243 (b : ℕ → ℕ) :
    ¬ 243 ∣ 1 + 3 * b 0 := by omega

theorem val1_mod729_ne_zero (b : ℕ → ℕ) :
    (1 + 3 * b 0) % 729 ≠ 0 := by omega

theorem val1_mod729_of_b0_mod243_zero {b : ℕ → ℕ}
    (h : b 0 % 243 = 0) : (1 + 3 * b 0) % 729 = 1 := by omega

end CollatzConjecture.BPeelMergeStage29
