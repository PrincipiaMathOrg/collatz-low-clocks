import Mathlib

/-!
Tightened `log_2 3 < 1539 / 971` bound plus the abstract
mu525 Gamma substitution (lean-fb32b5bf9fef, from
n-a57959eb75 / n-5f99cb18c1; mu525 paper+finite, not Lean).
Exact integer certificate `3 ^ 971 < 2 ^ 1539`, checked by
`decide` (kernel Nat comparison), following the landed
`LogbTwoThree485` pattern. This does NOT establish Gamma in
Lean without the SplitMu525 coverage bridge.
-/

namespace LogbTwoThree1539Mu525

set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

/-- Exact integer certificate. -/
theorem pow_bound_nat : (3 : ℕ) ^ 971 < 2 ^ 1539 := by decide

/-- Exact rational bound `log_2 3 < 1539 / 971`. -/
theorem logb_two_three_lt_1539_971 :
    Real.logb 2 3 < 1539 / 971 := by
  have hpow : (3 : ℝ) ^ 971 < 2 ^ 1539 := by
    exact_mod_cast pow_bound_nat
  have hlog : Real.logb 2 ((3 : ℝ) ^ 971)
      < Real.logb 2 ((2 : ℝ) ^ 1539) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow] at hlog
  simp only [Real.logb_self_eq_one
    (show (1 : ℝ) < 2 by norm_num)] at hlog
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 971)]
  push_cast at hlog
  linarith [hlog]

/-- Abstract substitution, reciprocal form: for `rho = 219/1000`
and any `L` with `log_2 3 < L ≤ 1539 / 971`,
`1 / (1 - rho * L) ≤ 971000 / 633959`. -/
theorem reciprocal_le {L : ℝ}
    (_hlog : Real.logb 2 3 < L) (hL : L ≤ 1539 / 971) :
    1 / (1 - (219 / 1000) * L) ≤ 971000 / 633959 := by
  have hmul : (219 / 1000 : ℝ) * L
      ≤ (219 / 1000) * (1539 / 971) :=
    mul_le_mul_of_nonneg_left hL (by norm_num)
  have hge : (633959 : ℝ) / 971000 ≤ 1 - (219 / 1000) * L := by
    norm_num at hmul ⊢
    linarith [hmul]
  have hden : (0 : ℝ) < 1 - (219 / 1000) * L := by
    have : (0 : ℝ) < 633959 / 971000 := by norm_num
    linarith [hge]
  rw [div_le_iff₀ hden]
  have hscaled := mul_le_mul_of_nonneg_left hge
    (show (0 : ℝ) ≤ 971000 / 633959 by norm_num)
  norm_num at hscaled ⊢
  linarith [hscaled]

/-- Abstract substitution, route form:
`(1/2) / (1 + 1 / (1 - rho * L)) ≥ 633959 / 3209918 > 79 / 400`
under the same explicit hypotheses. -/
theorem half_div_ge {L : ℝ}
    (hlog : Real.logb 2 3 < L) (hL : L ≤ 1539 / 971) :
    633959 / 3209918
      ≤ (1 / 2) / (1 + 1 / (1 - (219 / 1000) * L)) := by
  have hxle := reciprocal_le hlog hL
  have hmul : (219 / 1000 : ℝ) * L
      ≤ (219 / 1000) * (1539 / 971) :=
    mul_le_mul_of_nonneg_left hL (by norm_num)
  have hden : (0 : ℝ) < 1 - (219 / 1000) * L := by
    norm_num at hmul
    linarith [hmul]
  have hxpos : (0 : ℝ) < 1 / (1 - (219 / 1000) * L) := by positivity
  rw [le_div_iff₀ (by linarith [hxpos])]
  have hscaled := mul_le_mul_of_nonneg_left hxle
    (show (0 : ℝ) ≤ 633959 / 3209918 by norm_num)
  norm_num at hscaled ⊢
  linarith [hscaled]

/-- Corollary: the route quantity exceeds `79 / 400`. -/
theorem half_div_gt_79_400 {L : ℝ}
    (hlog : Real.logb 2 3 < L) (hL : L ≤ 1539 / 971) :
    79 / 400
      < (1 / 2) / (1 + 1 / (1 - (219 / 1000) * L)) := by
  have h := half_div_ge hlog hL
  have hlt : (79 : ℝ) / 400 < 633959 / 3209918 := by norm_num
  linarith [h, hlt]

#print axioms pow_bound_nat
#print axioms logb_two_three_lt_1539_971
#print axioms reciprocal_le
#print axioms half_div_ge
#print axioms half_div_gt_79_400

end LogbTwoThree1539Mu525
