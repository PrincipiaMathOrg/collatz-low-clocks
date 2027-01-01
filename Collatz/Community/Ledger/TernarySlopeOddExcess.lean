import Mathlib

/-!
# Ternary slope odd-excess invariant

Abstract exponent algebra from note `n-ef8d98fe73`: if the odd-excess
bookkeeping balances (`b + E = β + G`) and the ternary/binary weights
compare as `2^q * 3^E ≤ 2^h * 3^G`, then the logarithmic slope
`β * log 3 - h * log 2` is at most `b * log 3 - q * log 2`.
No Collatz definitions and no census data: this is the algebraic
upper-arm constraint only.
-/

namespace TernarySlopeOddExcess

/-- Taking logs of `2^q * 3^E ≤ 2^h * 3^G` and using `b + E = β + G`
gives the slope invariant `β * log 3 - h * log 2 ≤ b * log 3 - q * log 2`. -/
theorem slope_le_of_pow_le (β E G q h b : ℕ)
    (hbal : b + E = β + G)
    (hpow : (2 : ℝ) ^ q * (3 : ℝ) ^ E ≤ (2 : ℝ) ^ h * (3 : ℝ) ^ G) :
    (β : ℝ) * Real.log 3 - (h : ℝ) * Real.log 2 ≤
      (b : ℝ) * Real.log 3 - (q : ℝ) * Real.log 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ q * (3 : ℝ) ^ E := by positivity
  have hlog := Real.log_le_log hpos hpow
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hbal' : (b : ℝ) + (E : ℝ) = (β : ℝ) + (G : ℝ) := by exact_mod_cast hbal
  have hbal3 := congrArg (fun x : ℝ => x * Real.log 3) hbal'
  ring_nf at hbal3
  linarith

end TernarySlopeOddExcess
