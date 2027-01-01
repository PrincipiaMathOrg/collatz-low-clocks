import Mathlib
import Collatz.Community.Ledger.SturmianSurvivors35

/-!
# Real-logarithm corollary of `SturmianSurvivors35`

Instantiates `SturmianSurvivors35.survivor3` and `SturmianSurvivors35.survivor5` at
`α = 2 - Real.log 3 / Real.log 2`, using only `2^3 < 3^2` and `3^5 < 2^8` to establish
`2/5 < α < 1/2`.

Connection to Collatz: supports the rotation-comparisons route (`m-3be74b181699`,
`n-b88e0acb89`) toward `noNontrivialCycle` by proving `d = 3` and `d = 5` survive every
window length of part 14's local rounding/collision test on the actual Sturmian clock
of `log₂ 3`. Supporting lemma only; does not prove `noNontrivialCycle` or `noDivergentOrbit`.
-/

namespace CollatzConjecture.SturmianSurvivorsLog

open CollatzConjecture.SturmianSurvivors35

/-- Bounds `2/5 < 2 - log 3 / log 2 < 1/2` from `2^3 < 3^2` and `3^5 < 2^8`. -/
theorem alpha_log_bounds :
    2 / 5 < 2 - Real.log 3 / Real.log 2 ∧ 2 - Real.log 3 / Real.log 2 < 1 / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhi : (3 : ℝ) / 2 < Real.log 3 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hlog2]
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 3)
      (by norm_num : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have hlo : Real.log 3 / Real.log 2 < (8 : ℝ) / 5 := by
    rw [div_lt_div_iff₀ hlog2 (by norm_num)]
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < (3 : ℝ) ^ 5)
      (by norm_num : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  constructor <;> linarith

/-- `d₀ = 3` survives the part-14 local rounding and collision test for all `j : ℤ`
at `α = 2 - Real.log 3 / Real.log 2`. -/
theorem survivor3_log :
    let α := 2 - Real.log 3 / Real.log 2
    D3 α (th α 0) = 3 ∧
    (∀ j, eta D3 α j = -1 ∨ eta D3 α j = 0 ∨ eta D3 α j = 1) ∧
    (∀ j, b α (th α (j + 1)) = 1 → eta D3 α j * eta D3 α (j + 1) ≠ -1) := by
  obtain ⟨hlo, hhi⟩ := alpha_log_bounds
  exact survivor3 (by linarith) hhi

/-- `d₀ = 5` survives the part-14 local rounding and collision test for all `j : ℤ`
at `α = 2 - Real.log 3 / Real.log 2`. -/
theorem survivor5_log :
    let α := 2 - Real.log 3 / Real.log 2
    D5 α (th α 0) = 5 ∧
    (∀ j, eta D5 α j = -1 ∨ eta D5 α j = 0 ∨ eta D5 α j = 1) ∧
    (∀ j, b α (th α (j + 1)) = 1 → eta D5 α j * eta D5 α (j + 1) ≠ -1) := by
  obtain ⟨hlo, hhi⟩ := alpha_log_bounds
  exact survivor5 hlo hhi

end CollatzConjecture.SturmianSurvivorsLog
