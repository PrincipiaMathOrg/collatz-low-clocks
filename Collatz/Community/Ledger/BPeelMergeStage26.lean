import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage22

/-! [lean-i] lean-d9e43b7b3385 stage26 BACKUP do-not-submit until
stage22 landed: val1 mod243 classification for the run-boundary
consumer: val1 % 243 = 1 + 3 * (b 0 % 81); in particular 81 does
not divide val1 and val1 % 243 != 0. Abstract only; which b 0
values occur and Gamma are NOT established by this file.
mu0.525 paper+finite NOT Lean. -/

namespace CollatzConjecture.BPeelMergeStage26

theorem val1_mod243 (b : ℕ → ℕ) :
    (1 + 3 * b 0) % 243 = 1 + 3 * (b 0 % 81) := by omega

theorem val1_not_dvd_eightyone (b : ℕ → ℕ) :
    ¬ 81 ∣ 1 + 3 * b 0 := by omega

theorem val1_mod243_ne_zero (b : ℕ → ℕ) :
    (1 + 3 * b 0) % 243 ≠ 0 := by omega

theorem val1_mod243_of_b0_mod81_zero {b : ℕ → ℕ}
    (h : b 0 % 81 = 0) : (1 + 3 * b 0) % 243 = 1 := by omega

end CollatzConjecture.BPeelMergeStage26
