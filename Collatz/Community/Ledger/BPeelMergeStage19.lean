import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage18

/-! [lean-i] lean-d9e43b7b3385 stage19 BACKUP do-not-submit until
stage18 landed: val1 mod27 classification by b 0 mod9 for the
run-boundary consumer: val1 % 27 = 1 + 3 * (b 0 % 9), so
val1 % 27 is one of 1,4,7,10,13,16,19,22,25; in particular
9 does not divide val1. Abstract only; which b 0 values occur
and Gamma are NOT established by this file.
mu0.52 paper+finite NOT Lean; mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage19

theorem val1_mod27 (b : ℕ → ℕ) :
    (1 + 3 * b 0) % 27 = 1 + 3 * (b 0 % 9) := by omega

theorem val1_mod27_mem (b : ℕ → ℕ) :
    (1 + 3 * b 0) % 27 = 1 ∨ (1 + 3 * b 0) % 27 = 4 ∨
    (1 + 3 * b 0) % 27 = 7 ∨ (1 + 3 * b 0) % 27 = 10 ∨
    (1 + 3 * b 0) % 27 = 13 ∨ (1 + 3 * b 0) % 27 = 16 ∨
    (1 + 3 * b 0) % 27 = 19 ∨ (1 + 3 * b 0) % 27 = 22 ∨
    (1 + 3 * b 0) % 27 = 25 := by omega

theorem val1_not_dvd_nine (b : ℕ → ℕ) : ¬ 9 ∣ 1 + 3 * b 0 := by
  omega

theorem val1_mod27_of_b0_mod9_zero {b : ℕ → ℕ} (h : b 0 % 9 = 0) :
    (1 + 3 * b 0) % 27 = 1 := by omega

theorem val1_mod27_of_b0_mod9_four {b : ℕ → ℕ} (h : b 0 % 9 = 4) :
    (1 + 3 * b 0) % 27 = 13 := by omega

end CollatzConjecture.BPeelMergeStage19
