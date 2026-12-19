import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Proportional-excess obstruction constants

Part `lean-33e81b40eadf`, from note `n-92ba525025` sections 1–3.
Exact constants: `A = 27*196609/4`, `2^105 < 3^100`,
`2^1584 < 3^1000`, the bad-index coefficient arithmetic from
`-log cos(pi/8)`, and the expected-hit threshold
`1.005 * log 2 / log 3`.
-/

set_option maxRecDepth 10000

namespace CollatzConjecture.ProportionalExcessConstants

theorem A_eq : (27 : ℚ) * 196609 / 4 = 5308443 / 4 := by norm_num

theorem A_decimal : (27 : ℚ) * 196609 / 4 = 132711075 / 100 := by
  norm_num

theorem two_pow_105_lt : 2 ^ 105 < 3 ^ 100 := by decide +kernel

theorem two_pow_1584_lt : 2 ^ 1584 < 3 ^ 1000 := by decide +kernel

theorem three_pow_63_lt : 3 ^ 63 < 2 ^ 100 := by decide +kernel

theorem log_ratio_lt_of_pow {a b : ℝ} {n m : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hn : 0 < n) (h : a ^ n < b ^ m) :
    Real.log a / Real.log b < m / n := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hlog : (n : ℝ) * Real.log a < (m : ℝ) * Real.log b := by
    have hpow : Real.log (a ^ n) < Real.log (b ^ m) :=
      Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at hpow
  rw [div_lt_div_iff₀ hlogb (by exact_mod_cast hn)]
  linarith [hlog]

theorem log_ratio_gt_of_pow {a b : ℝ} {n m : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hm : 0 < m) (h : b ^ n < a ^ m) :
    (n : ℝ) / m < Real.log a / Real.log b := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hlog : (n : ℝ) * Real.log b < (m : ℝ) * Real.log a := by
    have hpow : Real.log (b ^ n) < Real.log (a ^ m) :=
      Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at hpow
  rw [div_lt_div_iff₀ (by exact_mod_cast hm) hlogb]
  linarith [hlog]

set_option maxRecDepth 100000 in
theorem log_ratio_lt : Real.log 2 / Real.log 3 < 1000 / 1584 := by
  have h := log_ratio_lt_of_pow (a := 2) (b := 3) (n := 1584) (m := 1000)
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast two_pow_1584_lt)
  exact h

set_option maxRecDepth 100000 in
theorem log_ratio_gt : (63 : ℝ) / 100 < Real.log 2 / Real.log 3 := by
  have h := log_ratio_gt_of_pow (a := 2) (b := 3) (n := 63) (m := 100)
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast three_pow_63_lt)
  exact h

/-- Expected-hit threshold bounds:
`0.633 < 1.005 * log 2 / log 3 < 0.635`. -/
theorem threshold_bounds :
    (633 : ℝ) / 1000 < 1005 / 1000 * (Real.log 2 / Real.log 3) ∧
    1005 / 1000 * (Real.log 2 / Real.log 3) < 635 / 1000 := by
  constructor
  · have h := log_ratio_gt
    nlinarith
  · have h := log_ratio_lt
    nlinarith

/-- Expected-hit exponent positivity: if
`eta < 1.005 * log 2 / log 3` then `1.005 * log 2 - eta * log 3 > 0`. -/
theorem expected_exponent_pos {eta : ℝ}
    (heta : eta < 1005 / 1000 * (Real.log 2 / Real.log 3)) :
    0 < 1005 / 1000 * Real.log 2 - eta * Real.log 3 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h := mul_lt_mul_of_pos_right heta hlog3
  rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hlog3)] at h
  linarith

/-- Bad-index coefficient arithmetic: given the per-index factor
bound `-log cos(pi/8) ≥ 0.079` (as explicit hypothesis, the
trigonometric input), a product exceeding `3^{-2 eta M}` forces
the number `B` of bad indices to satisfy `B ≤ 27.9 * eta * M`
whenever `B * 0.079 ≤ 2 * eta * M * log 3` and `log 3 ≤ 1.099`. -/
theorem bad_index_bound {B eta M : ℝ}
    (hB : B * (79 / 1000) ≤ 2 * eta * M * Real.log 3)
    (hlog3 : Real.log 3 ≤ 1099 / 1000)
    (hetaM : 0 ≤ eta * M) :
    B ≤ 279 / 10 * (eta * M) := by
  have h1 : 2 * eta * M * Real.log 3 ≤ 2 * (eta * M) * (1099 / 1000) := by
    have := mul_le_mul_of_nonneg_left hlog3 (by positivity : (0:ℝ) ≤ 2 * (eta * M))
    linarith [this]
  nlinarith [hB, h1, hetaM]

/-- Finite-check bound exponent arithmetic (section 1):
`log2 (2*1043*(3/2)^h/A)` form is recorded as the exact rational
prefactor `2*1043/A = 8344/5308443`. -/
theorem prefactor_eq :
    2 * 1043 / ((27 : ℚ) * 196609 / 4) = 8344 / 5308443 := by
  norm_num

#print axioms two_pow_1584_lt
#print axioms threshold_bounds
#print axioms bad_index_bound

end CollatzConjecture.ProportionalExcessConstants
