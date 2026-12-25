import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage32

/-! [lean-i] lean-d9e43b7b3385 stage35 BACKUP do-not-submit until
stage32 landed: val1 mod6561 classification for the run-boundary
consumer: val1 % 6561 = 1 + 3 * (b 0 % 2187); in particular 2187
does not divide val1 and val1 % 6561 != 0. Abstract only; which
b 0 values occur and Gamma are NOT established by this file.
mu0.525 paper+finite NOT Lean. -/

namespace CollatzConjecture.BPeelMergeStage35

theorem val1_mod6561 (b : ℕ → ℕ) :
    (1 + 3 * b 0) % 6561 = 1 + 3 * (b 0 % 2187) := by omega

theorem val1_not_dvd_2187 (b : ℕ → ℕ) :
    ¬ 2187 ∣ 1 + 3 * b 0 := by omega

theorem val1_mod6561_ne_zero (b : ℕ → ℕ) :
    (1 + 3 * b 0) % 6561 ≠ 0 := by omega

theorem val1_mod6561_of_b0_mod2187_zero {b : ℕ → ℕ}
    (h : b 0 % 2187 = 0) : (1 + 3 * b 0) % 6561 = 1 := by omega

end CollatzConjecture.BPeelMergeStage35
