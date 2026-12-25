import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage17

/-! [lean-i] lean-d9e43b7b3385 stage18 BACKUP do-not-submit until
stage17 landed: val1 mod9 classification by b 0 mod3 for the
run-boundary consumer: b 0 % 3 = 0 gives val1 % 9 = 1,
= 1 gives 4, = 2 gives 7; in particular val1 % 9 != 0 and
val1 is not divisible by 3. Abstract only; which b 0 values
occur and Gamma are NOT established by this file.
mu0.52 paper+finite NOT Lean; mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage18

theorem val1_mod9_of_b0_mod3_zero {b : ℕ → ℕ} (h : b 0 % 3 = 0) :
    (1 + 3 * b 0) % 9 = 1 := by omega

theorem val1_mod9_of_b0_mod3_one {b : ℕ → ℕ} (h : b 0 % 3 = 1) :
    (1 + 3 * b 0) % 9 = 4 := by omega

theorem val1_mod9_of_b0_mod3_two {b : ℕ → ℕ} (h : b 0 % 3 = 2) :
    (1 + 3 * b 0) % 9 = 7 := by omega

theorem val1_not_dvd_three (b : ℕ → ℕ) : ¬ 3 ∣ 1 + 3 * b 0 := by
  omega

theorem val1_mod9_ne_zero (b : ℕ → ℕ) : (1 + 3 * b 0) % 9 ≠ 0 := by
  omega

end CollatzConjecture.BPeelMergeStage18
