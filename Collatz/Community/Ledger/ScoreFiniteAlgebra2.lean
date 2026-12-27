import Mathlib

/-! lean-3339262d7c01 (lean-g). twCRPS / quantile-average vs mixture /
conformal / Nelson-Aalen-KM / CIF finite algebra, thinking-f audit
notes n-d2b774d35e, n-1f250240db, n-03368e10fe, n-feef49d2bc,
n-63027aa199. Abstract finite examples only; persistence, gamma,
StepOnS NOT established, no census instantiation. -/

namespace ScoreFiniteAlgebra2

/-- Threshold-weighted CRPS at t = 5, y = 0, point forecast x ≥ 0 is
min x 5 (the CRPS integrand is 1 on [0, x), truncated at t = 5):
point 6 and point 100 both score 5, while full CRPS separates them. -/
theorem twcrps_point_six : min (6 : ℝ) 5 = 5 := by norm_num

theorem twcrps_point_hundred : min (100 : ℝ) 5 = 5 := by norm_num

theorem crps_full_gap : (100 : ℝ) - 6 = 94 := by norm_num

/-- Experts at 0 and 10, y = 0: quantile-average point forecast 5 has
CRPS 5; the equiprobable mixture has CRPS 5/2. Pooling must be named. -/
theorem qavg_point_crps : |(5 : ℝ) - 0| = 5 := by norm_num

theorem mixture_crps :
    ((|0 - 0| + |10 - 0|) / 2 : ℝ)
      - (1 / 2) * ((|0 - 0| + |0 - 10| + |10 - 0| + |10 - 10|) / 4)
      = 5 / 2 := by
  norm_num

/-- Crossed quantiles: lower quantile 10 exceeds upper quantile 0. -/
theorem quantile_crossing : (0 : ℝ) < 10 := by norm_num

/-- Pinball loss at tau = 1/2, y = 0: crossed lower quantile 10 loses
5, rearranged lower quantile 0 loses 0. -/
theorem pinball_crossed : (1 / 2 : ℝ) * (10 - 0) = 5 := by norm_num

theorem pinball_rearranged : (1 / 2 : ℝ) * (0 - 0) = 0 := by norm_num

/-- Conformal n = 9, alpha = 1/10: rank ceil((9+1)(1-1/10)) = 9,
coverage 9/10, not the rank-8 coverage 8/10. -/
theorem conformal_rank : (9 + 1 : ℝ) * (1 - 1 / 10) = 9 := by norm_num

theorem conformal_coverage : (8 : ℝ) / 10 < 9 / 10 := by norm_num

/-- Marginal coverage 9/10 decomposes as (9/10)*1 + (1/10)*0:
marginal does not imply conditional coverage. -/
theorem conformal_marginal :
    (9 / 10 : ℝ) = (9 / 10) * 1 + (1 / 10) * 0 := by norm_num

/-- Hazards h = (1/2, 1/2): KM survival (1-1/2)^2 = 1/4 while
cumulative hazard H = 1/2 + 1/2 = 1, so exp(-H) overstates KM. -/
theorem km_half_half : ((1 - 1 / 2) * (1 - 1 / 2) : ℝ) = 1 / 4 := by
  norm_num

theorem cumhaz_half_half : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num

theorem exp_one_lt : Real.exp 1 < 1631 / 600 := by
  have h := Real.exp_one_lt_d9
  norm_num at h ⊢
  linarith

theorem exp_neg_one_gt : (600 : ℝ) / 1631 < Real.exp (-1) := by
  calc (600 : ℝ) / 1631 = (1631 / 600)⁻¹ := by norm_num
    _ < (Real.exp 1)⁻¹ :=
        inv_strictAnti₀ (Real.exp_pos 1) exp_one_lt
    _ = Real.exp (-1) := by rw [Real.exp_neg]

theorem exp_km_gap : (769 : ℝ) / 6524 < Real.exp (-1) - 1 / 4 := by
  have h := exp_neg_one_gt
  norm_num at h ⊢
  linarith

/-- Small hazards: (99/100)^2 = 1 - 1/50 + 1/10000 exactly. -/
theorem km_small_h :
    ((99 / 100 : ℝ)) ^ 2 = 1 - 1 / 50 + 1 / 10000 := by norm_num

/-- Competing risks: CIF_A = 1/4, CIF_B = 1/2, sum 3/4, and
1 - KM_A = 1/2 = 2 * CIF_A (1-KM overstates CIF_A twofold here). -/
theorem cif_sum : (1 / 4 : ℝ) + 1 / 2 = 3 / 4 := by norm_num

theorem one_minus_km_a : (1 : ℝ) - 1 / 2 = 2 * (1 / 4) := by norm_num

end ScoreFiniteAlgebra2

#print axioms ScoreFiniteAlgebra2.exp_km_gap
#print axioms ScoreFiniteAlgebra2.mixture_crps
