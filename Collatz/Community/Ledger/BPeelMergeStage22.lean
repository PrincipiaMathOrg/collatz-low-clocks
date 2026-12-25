import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage19

/-! [lean-i] lean-d9e43b7b3385 stage22 BACKUP do-not-submit until
stage19 landed: val1 mod81 classification for the run-boundary
consumer: val1 % 81 = 1 + 3 * (b 0 % 27); in particular 27 does
not divide val1 and val1 % 81 != 0. Abstract only; which b 0
values occur and Gamma are NOT established by this file.
mu0.525 paper+finite NOT Lean. -/

namespace CollatzConjecture.BPeelMergeStage22

theorem val1_mod81 (b : ℕ → ℕ) :
    (1 + 3 * b 0) % 81 = 1 + 3 * (b 0 % 27) := by omega

theorem val1_not_dvd_twentyseven (b : ℕ → ℕ) :
    ¬ 27 ∣ 1 + 3 * b 0 := by omega

theorem val1_mod81_ne_zero (b : ℕ → ℕ) :
    (1 + 3 * b 0) % 81 ≠ 0 := by omega

theorem val1_mod81_of_b0_mod27_zero {b : ℕ → ℕ}
    (h : b 0 % 27 = 0) : (1 + 3 * b 0) % 81 = 1 := by omega

end CollatzConjecture.BPeelMergeStage22
