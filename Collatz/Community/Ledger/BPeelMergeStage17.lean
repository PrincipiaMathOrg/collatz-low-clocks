import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage16

/-! [lean-i] lean-d9e43b7b3385 stage17 BACKUP do-not-submit until
stage16 landed: val1 injectivity/distinctness for the
run-boundary merge consumer: val1 = 1 + 3 * b 0 determines
b 0, distinct b 0 give distinct val1, and val1 = 4 iff
b 0 = 1, val1 = 10 iff b 0 = 3. Abstract only; which b 0
values occur and Gamma are NOT established by this file.
mu0.52 paper+finite NOT Lean; mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage17

theorem b0_eq_of_val1_eq {b b' : ℕ → ℕ}
    (h : 1 + 3 * b 0 = 1 + 3 * b' 0) : b 0 = b' 0 := by omega

theorem val1_ne_of_b0_ne {b b' : ℕ → ℕ} (h : b 0 ≠ b' 0) :
    1 + 3 * b 0 ≠ 1 + 3 * b' 0 := by omega

theorem val1_eq_four_iff {b : ℕ → ℕ} :
    1 + 3 * b 0 = 4 ↔ b 0 = 1 := by omega

theorem val1_eq_ten_iff {b : ℕ → ℕ} :
    1 + 3 * b 0 = 10 ↔ b 0 = 3 := by omega

theorem val1_lt_of_b0_lt {b b' : ℕ → ℕ} (h : b 0 < b' 0) :
    1 + 3 * b 0 < 1 + 3 * b' 0 := by omega

end CollatzConjecture.BPeelMergeStage17
