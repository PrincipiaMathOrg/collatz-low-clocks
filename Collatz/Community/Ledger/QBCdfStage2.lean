import Mathlib

/- [lean-b] lean-bc542e5fa252 stage2 abstract core.
   Density factor 1/(y-a)+1/(b-y) (the branchwise derivative of
   log R(y), R(y)=k(y-a)/(b-y)) exact endpoint values and jumps
   at the four Q(B) branch joins (n-82c4d51a9f), plus CDF join
   values F=ln(R)/ln(3/2) ordering. M-piece formula and
   log-uniform measure are caller hypotheses: CDF/density of
   the actual measure NOT established. -/

namespace QBCdfStage2

/-- Density factor is positive strictly inside (a,b). -/
theorem density_factor_pos (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    0 < 1 / (y - a) + 1 / (b - y) := by
  positivity

/-- Density factor closed form: (b-a)/((y-a)(b-y)). -/
theorem density_factor_eq (a b y : ℝ) (h1 : y - a ≠ 0) (h2 : b - y ≠ 0) :
    1 / (y - a) + 1 / (b - y) = (b - a) / ((y - a) * (b - y)) := by
  field_simp [h1, h2]
  ring

/-- Exact density-factor endpoint values per branch (rational):
    branch0 at 245/1296 and 263/1368; branch1 at 263/1368, 81/416;
    branch2 at 81/416, 1907/9280; branch3 at 1907/9280, 7229/34992. -/
theorem density_endpoint_values :
    (1 : ℚ) / (245/1296 - 1/8) + 1 / (1/4 - 245/1296) = 209952/6557 ∧
    (1 : ℚ) / (263/1368 - 1/8) + 1 / (1/4 - 263/1368) = 58482/1817 ∧
    (1 : ℚ) / (263/1368 - 1/8) + 1 / (3/8 - 263/1368) = 58482/2875 ∧
    (1 : ℚ) / (81/416 - 1/8) + 1 / (3/8 - 81/416) = 43264/2175 ∧
    (1 : ℚ) / (81/416 - 1/8) + 1 / (7/16 - 81/416) = 54080/2929 ∧
    (1 : ℚ) / (1907/9280 - 1/8) + 1 / (7/16 - 1907/9280)
      = 26912000/1608291 ∧
    (1 : ℚ) / (1907/9280 - 3/16) + 1 / (7/16 - 1907/9280)
      = 21529600/359551 ∧
    (1 : ℚ) / (7229/34992 - 3/16) + 1 / (7/16 - 7229/34992)
      = 4782969/84335 := by
  norm_num

/-- Jumps at interior joins: density factor drops at 263/1368 and
    81/416, and jumps UP at 1907/9280 (right value is the sup side,
    n-82c4d51a9f). -/
theorem density_jumps :
    (58482/2875 : ℚ) < 58482/1817 ∧
    (54080/2929 : ℚ) < 43264/2175 ∧
    (26912000/1608291 : ℚ) < 21529600/359551 := by
  norm_num

/-- CDF join values are strictly increasing: with R joins
    1 < 92/83 < 290/249 < 3030/2153 < 3/2 (stage1), the values
    ln(R)/ln(3/2) increase from 0 to 1. -/
theorem cdf_join_order :
    Real.log 1 / Real.log (3/2) = 0 ∧
    Real.log (3/2) / Real.log (3/2) = 1 ∧
    Real.log (92/83) / Real.log (3/2)
      < Real.log (290/249) / Real.log (3/2) ∧
    Real.log (290/249) / Real.log (3/2)
      < Real.log (3030/2153) / Real.log (3/2) ∧
    Real.log (3030/2153) / Real.log (3/2)
      < Real.log (3/2) / Real.log (3/2) := by
  have hpos : (0 : ℝ) < Real.log (3/2) := by
    apply Real.log_pos; norm_num
  refine ⟨by simp, div_self (ne_of_gt hpos), ?_, ?_, ?_⟩ <;>
    rw [div_eq_mul_inv, div_eq_mul_inv] <;>
    apply mul_lt_mul_of_pos_right _ (inv_pos.mpr hpos) <;>
    apply Real.log_lt_log (by norm_num) (by norm_num)

end QBCdfStage2
