import Mathlib

/-!
Tightened log_2(3) bound (lean-bd602c07b5f7, thinking-g
n-594d1acf44). Consumer: Gamma(mu) map in n-594d1acf44 /
n-ffec5b9f0c, replacing L = 317/200 by 485/306.
Exact integer certificate 3^306 < 2^485, checked by decide
(kernel Nat comparison).
-/

namespace LogbTwoThree485

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

/-- Exact rational bound `log_2 3 < 485 / 306`, from
`3 ^ 306 < 2 ^ 485`. -/
theorem logb_two_three_lt_485_306 :
    Real.logb 2 3 < 485 / 306 := by
  have hpow_nat : (3 : ℕ) ^ 306 < 2 ^ 485 := by decide
  have hpow : (3 : ℝ) ^ 306 < 2 ^ 485 := by
    exact_mod_cast hpow_nat
  have hlog : Real.logb 2 ((3 : ℝ) ^ 306)
      < Real.logb 2 ((2 : ℝ) ^ 485) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow] at hlog
  simp only [Real.logb_self_eq_one
    (show (1 : ℝ) < 2 by norm_num)] at hlog
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 306)]
  push_cast at hlog
  linarith [hlog]

/-- Corollary: the tightened bound improves on 317 / 200. -/
theorem logb_two_three_lt_317_200 :
    Real.logb 2 3 < 317 / 200 := by
  have h := logb_two_three_lt_485_306
  have hlt : (485 : ℝ) / 306 < 317 / 200 := by norm_num
  linarith

#print axioms logb_two_three_lt_485_306
#print axioms logb_two_three_lt_317_200

end LogbTwoThree485
