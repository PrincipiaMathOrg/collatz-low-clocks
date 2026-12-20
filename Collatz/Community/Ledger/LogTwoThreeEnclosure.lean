import Mathlib
import Collatz.Community.Ledger.PowerCompare

/-! # `log₂ 3` to 36 digits

Integer power comparisons give rational bounds for `log₂ 3 = Real.logb 2 3`:
`2^a < 3^b` means `a / b < log₂ 3` (`div_lt_logb`) and `3^b < 2^a` means `log₂ 3 < a / b`
(`logb_lt_div`); in terms of natural logarithms, `a log 2 < b log 3` (`mul_log_lt`) and
`b log 3 < a log 2` (`mul_log_gt`).

With the consecutive convergents `630118245525664765/397560349370386783` and
`6724555128221608268/4242721909926539673` of `log₂ 3`, compared by `PowerCompare`:
`1.584962500721156181453738943947816508 < log₂ 3 < 1.584962500721156181453738943947816510`
(`decimal`).
Mathlib's own bounds for `Real.log 2` have 9 digits. -/

namespace CollatzConjecture.LogTwoThreeEnclosure

theorem mul_log_lt {a b : ℕ} (h : 2 ^ a < 3 ^ b) : (a : ℝ) * Real.log 2 < b * Real.log 3 := by
  have h' : (2 : ℝ) ^ a < (3 : ℝ) ^ b := by exact_mod_cast h
  have := Real.log_lt_log (by positivity) h'
  rwa [Real.log_pow, Real.log_pow] at this

theorem mul_log_gt {a b : ℕ} (h : 3 ^ b < 2 ^ a) : (b : ℝ) * Real.log 3 < a * Real.log 2 := by
  have h' : (3 : ℝ) ^ b < (2 : ℝ) ^ a := by exact_mod_cast h
  have := Real.log_lt_log (by positivity) h'
  rwa [Real.log_pow, Real.log_pow] at this

theorem div_lt_logb {a b : ℕ} (hb : 0 < b) (h : 2 ^ a < 3 ^ b) :
    (a : ℝ) / b < Real.logb 2 3 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Real.logb, lt_div_iff₀ hl2, div_mul_eq_mul_div, div_lt_iff₀ hb']
  linarith [mul_log_lt h]

theorem logb_lt_div {a b : ℕ} (hb : 0 < b) (h : 3 ^ b < 2 ^ a) :
    Real.logb 2 3 < (a : ℝ) / b := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Real.logb, div_lt_iff₀ hl2, div_mul_eq_mul_div, lt_div_iff₀ hb']
  linarith [mul_log_gt h]

theorem pow_lower : 2 ^ 6724555128221608268 < 3 ^ 4242721909926539673 :=
  PowerCompare.pow_lt_pow_of_check (f := 72) (by decide +kernel)

theorem pow_upper : 3 ^ 397560349370386783 < 2 ^ 630118245525664765 :=
  PowerCompare.pow_lt_pow_of_check (f := 72) (by decide +kernel)

theorem lower : (6724555128221608268 : ℝ) / 4242721909926539673 < Real.logb 2 3 := by
  exact_mod_cast div_lt_logb (by norm_num) pow_lower

theorem upper : Real.logb 2 3 < (630118245525664765 : ℝ) / 397560349370386783 := by
  exact_mod_cast logb_lt_div (by norm_num) pow_upper

/-- `log₂ 3 = 1.58496250072115618145373894394781650…`. -/
theorem decimal : (1.584962500721156181453738943947816508 : ℝ) < Real.logb 2 3 ∧
    Real.logb 2 3 < 1.584962500721156181453738943947816510 :=
  ⟨lt_trans (by norm_num) lower, lt_trans upper (by norm_num)⟩

end CollatzConjecture.LogTwoThreeEnclosure
