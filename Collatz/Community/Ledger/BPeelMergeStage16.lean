import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage7

/-! [lean-i] lean-d9e43b7b3385 stage16 BACKUP do-not-submit until
stage7 landed: val1 arithmetic package for the run-boundary
consumer. val1 = 1 + 3 * b 0; if b 0 is odd then
val1 = 4 + 6 * t for b 0 = 2 * t + 1, so val1 % 6 = 4 and
val1 >= 4; concrete b 0 = 1 gives val1 = 4, b 0 = 3 gives
val1 = 10. Abstract only; which b 0 values occur, oddpart/LTE
instantiation and Gamma are NOT established by this file.
mu0.52 paper+finite NOT Lean; mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage16

open CollatzConjecture.BPeelMergeStage7

theorem val1_eq_of_b0_odd {b : ℕ → ℕ} (h : Odd (b 0)) :
    ∃ t, b 0 = 2 * t + 1 ∧ 1 + 3 * b 0 = 4 + 6 * t := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht, by omega⟩

theorem val1_mod6_of_b0_odd {b : ℕ → ℕ} (h : Odd (b 0)) :
    (1 + 3 * b 0) % 6 = 4 := by
  obtain ⟨t, -, hval⟩ := val1_eq_of_b0_odd h
  omega

theorem val1_ge_four_of_b0_odd {b : ℕ → ℕ} (h : Odd (b 0)) :
    4 ≤ 1 + 3 * b 0 := by
  obtain ⟨t, -, hval⟩ := val1_eq_of_b0_odd h
  omega

theorem val1_of_b0_one {b : ℕ → ℕ} (h : b 0 = 1) :
    1 + 3 * b 0 = 4 := by omega

theorem val1_of_b0_three {b : ℕ → ℕ} (h : b 0 = 3) :
    1 + 3 * b 0 = 10 := by omega

theorem val1_mod3_of_b0 (b : ℕ → ℕ) : (1 + 3 * b 0) % 3 = 1 :=
  val1_package b

end CollatzConjecture.BPeelMergeStage16
