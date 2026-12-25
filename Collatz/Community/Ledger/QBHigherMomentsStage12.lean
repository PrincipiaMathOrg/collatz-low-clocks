import Mathlib

/-! [lean-i] lean-deee864d6161 stage12 BACKUP do-not-submit:
1e-6 bounds for log 2, log 3, log (3/2) from Mathlib d9 bounds,
supplying stage9/stage10 hypotheses for these three.
Exact mirror: log 2 = 0.6931471805599453,
log 3 = 1.0986122886681098, log (3/2) = 0.4054651081081644.
Q(B) moments are NOT established by this file alone.
Suspect: d9 lemma names/bounds in current Mathlib. -/

namespace CollatzConjecture.QBHigherMomentsStage12

open Real

theorem log_two_bounds :
    693147 / 1000000 < log 2 ∧ log 2 < 693148 / 1000000 := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_three_bounds :
    1098612 / 1000000 < log 3 ∧ log 3 < 1098613 / 1000000 := by
  constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

theorem log_three_half_bounds :
    405465 / 1000000 < log (3 / 2) ∧ log (3 / 2) < 405466 / 1000000 := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

end CollatzConjecture.QBHigherMomentsStage12
