import Mathlib.Tactic

namespace ToyRateArithmetic

/-- Toy rate arithmetic: average 4394/15000 = 2197/7500 ≈ 0.29293
    is below 1/3, and rate 4394/1000000 < 5/1000 = c, so a uniform
    c = 0.005 bound exceeds the toy maximum exponent. -/
theorem toy_average_lt_third : (2197 : ℚ) / 7500 < 1 / 3 := by norm_num

theorem toy_rate_lt_c : (4394 : ℚ) / 1000000 < 5 / 1000 := by norm_num

theorem toy_shortfall : (5 : ℚ) / 1000 - 4394 / 1000000 = 606 / 1000000 := by
  norm_num

theorem redesigned_target : (43 : ℚ) / 10000 < 4394 / 1000000 := by norm_num

/-- Run forcing: if a run of length r forces divisibility by 2^r and
    the ambient modulus is 2^M with r ≤ M, the density is at most
    2^(M-r)/2^M = 1/2^r in integer form. -/
theorem run_density (M r : ℕ) (hr : r ≤ M) :
    2 ^ (M - r) * 2 ^ r = 2 ^ M := by
  rw [← pow_add]
  congr 1
  omega

#print axioms toy_rate_lt_c
#print axioms run_density

end ToyRateArithmetic
