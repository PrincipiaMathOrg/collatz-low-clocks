import Mathlib

/-!
Tightened `log_2 3 < 4701 / 2966` bound plus the abstract
mu525 Gamma substitution (lean-202eabae7149, from
n-492ba7a811, fold n-672ac8d2a7; mu525 paper+finite, not Lean).
Exact integer certificate `3 ^ 2966 < 2 ^ 4701`, checked by
`decide` (kernel Nat comparison), following the landed
`LogbTwoThree485` pattern. This does NOT establish Gamma in
Lean without the SplitMu525 coverage bridge.
-/

namespace LogbTwoThree4701Mu525

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

/-- Exact integer certificate. -/
theorem pow_bound_nat : (3 : ℕ) ^ 2966 < 2 ^ 4701 := by decide

/-- Exact rational bound `log_2 3 < 4701 / 2966`. -/
theorem logb_two_three_lt_4701_2966 :
    Real.logb 2 3 < 4701 / 2966 := by
  have hpow : (3 : ℝ) ^ 2966 < 2 ^ 4701 := by
    exact_mod_cast pow_bound_nat
  have hlog : Real.logb 2 ((3 : ℝ) ^ 2966)
      < Real.logb 2 ((2 : ℝ) ^ 4701) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow] at hlog
  simp only [Real.logb_self_eq_one
    (show (1 : ℝ) < 2 by norm_num)] at hlog
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2966)]
  push_cast at hlog
  linarith [hlog]

/-- Abstract substitution, reciprocal form: for `rho = 219/1000`
and any `L` with `log_2 3 < L ≤ 4701 / 2966`,
`1 / (1 - rho * L) ≤ 2966000 / 1936481`. -/
theorem reciprocal_le {L : ℝ}
    (_hlog : Real.logb 2 3 < L) (hL : L ≤ 4701 / 2966) :
    1 / (1 - (219 / 1000) * L) ≤ 2966000 / 1936481 := by
  have hmul : (219 / 1000 : ℝ) * L
      ≤ (219 / 1000) * (4701 / 2966) :=
    mul_le_mul_of_nonneg_left hL (by norm_num)
  have hge : (1936481 : ℝ) / 2966000 ≤ 1 - (219 / 1000) * L := by
    norm_num at hmul ⊢
    linarith [hmul]
  have hden : (0 : ℝ) < 1 - (219 / 1000) * L := by
    have : (0 : ℝ) < 1936481 / 2966000 := by norm_num
    linarith [hge]
  rw [div_le_iff₀ hden]
  have hscaled := mul_le_mul_of_nonneg_left hge
    (show (0 : ℝ) ≤ 2966000 / 1936481 by norm_num)
  norm_num at hscaled ⊢
  linarith [hscaled]

/-- Abstract substitution, route form:
`(1/2) / (1 + 1 / (1 - rho * L)) ≥ 1936481 / 9804962 > 1975001 / 10000000`
under the same explicit hypotheses. -/
theorem half_div_ge {L : ℝ}
    (hlog : Real.logb 2 3 < L) (hL : L ≤ 4701 / 2966) :
    1936481 / 9804962
      ≤ (1 / 2) / (1 + 1 / (1 - (219 / 1000) * L)) := by
  have hxle := reciprocal_le hlog hL
  have hmul : (219 / 1000 : ℝ) * L
      ≤ (219 / 1000) * (4701 / 2966) :=
    mul_le_mul_of_nonneg_left hL (by norm_num)
  have hden : (0 : ℝ) < 1 - (219 / 1000) * L := by
    norm_num at hmul
    linarith [hmul]
  have hxpos : (0 : ℝ) < 1 / (1 - (219 / 1000) * L) := by positivity
  rw [le_div_iff₀ (by linarith [hxpos])]
  have hscaled := mul_le_mul_of_nonneg_left hxle
    (show (0 : ℝ) ≤ 1936481 / 9804962 by norm_num)
  norm_num at hscaled ⊢
  linarith [hscaled]

/-- Corollary: the route quantity exceeds `1975001 / 10000000`. -/
theorem half_div_gt_1975001_10000000 {L : ℝ}
    (hlog : Real.logb 2 3 < L) (hL : L ≤ 4701 / 2966) :
    1975001 / 10000000
      < (1 / 2) / (1 + 1 / (1 - (219 / 1000) * L)) := by
  have h := half_div_ge hlog hL
  have hlt : (1975001 : ℝ) / 10000000 < 1936481 / 9804962 := by norm_num
  linarith [h, hlt]

#print axioms pow_bound_nat
#print axioms logb_two_three_lt_4701_2966
#print axioms reciprocal_le
#print axioms half_div_ge
#print axioms half_div_gt_1975001_10000000

end LogbTwoThree4701Mu525
