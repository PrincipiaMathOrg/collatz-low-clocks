import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage29

/-! [lean-i] lean-d9e43b7b3385 stage32 BACKUP do-not-submit until
stage29 landed: val1 mod2187 classification for the run-boundary
consumer: val1 % 2187 = 1 + 3 * (b 0 % 729); in particular 729
does not divide val1 and val1 % 2187 != 0. Abstract only; which
b 0 values occur and Gamma are NOT established by this file.
mu0.525 paper+finite NOT Lean. -/

namespace CollatzConjecture.BPeelMergeStage32

theorem val1_mod2187 (b : ℕ → ℕ) :
    (1 + 3 * b 0) % 2187 = 1 + 3 * (b 0 % 729) := by omega

theorem val1_not_dvd_729 (b : ℕ → ℕ) :
    ¬ 729 ∣ 1 + 3 * b 0 := by omega

theorem val1_mod2187_ne_zero (b : ℕ → ℕ) :
    (1 + 3 * b 0) % 2187 ≠ 0 := by omega

theorem val1_mod2187_of_b0_mod729_zero {b : ℕ → ℕ}
    (h : b 0 % 729 = 0) : (1 + 3 * b 0) % 2187 = 1 := by omega

end CollatzConjecture.BPeelMergeStage32
