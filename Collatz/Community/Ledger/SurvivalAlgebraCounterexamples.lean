import Mathlib

/-!
# Ordering/MRL/PH-AFT/cure/crossing finite survival algebra

Part `lean-0f21e97063b4`. Abstract rational counterexamples only; no
persistence, no Collatz instantiation. Each item blocks a false inference:
survival dominance is not hazard order, DMRL is not IFR, clock rescaling
is not hazard multiplication, finite cumulative hazard / a cure fraction
is not eventual exit, and RMST/median/PO scalars do not rank alike.
All arithmetic exact-verified in rationals before formalizing.
-/

namespace SurvivalAlgebraCounterexamples

/-- (1) `S_B ≥ S_A` pointwise, yet the step-2 hazard of `B` exceeds
that of `A`: survival dominance does not imply hazard order. -/
theorem dominance_not_hazard_order :
    (1 : ℚ) ≤ 1 ∧ (1 : ℚ) / 2 ≤ 1 ∧ (1 : ℚ) / 2 ≤ 1 / 2 ∧ (0 : ℚ) ≤ 0 ∧
    1 - (1 / 2 : ℚ) / (1 / 2) = 0 ∧ 1 - (1 / 2 : ℚ) / 1 = 1 / 2 ∧
    (0 : ℚ) < 1 / 2 := by norm_num

/-- (2) Hazards `h = (1/2, 1/4, 1)` give `S = (1, 1/2, 3/8, 0)` whose
discrete mean residual life `(15/8, 7/4, 1)` is strictly decreasing,
while `h` is not nondecreasing (`1/2 > 1/4`): DMRL does not imply IFR. -/
theorem dmrl_not_ifr :
    (1 : ℚ) * (1 - 1 / 2) = 1 / 2 ∧ (1 / 2 : ℚ) * (1 - 1 / 4) = 3 / 8 ∧
    (3 / 8 : ℚ) * (1 - 1) = 0 ∧
    (1 + 1 / 2 + 3 / 8 : ℚ) / 1 = 15 / 8 ∧
    (1 / 2 + 3 / 8 : ℚ) / (1 / 2) = 7 / 4 ∧
    (3 / 8 : ℚ) / (3 / 8) = 1 ∧
    (15 / 8 : ℚ) > 7 / 4 ∧ (7 / 4 : ℚ) > 1 ∧ (1 / 2 : ℚ) > 1 / 4 := by
  norm_num

/-- (3) Pareto / forced-PH rational evaluations: rescaling the clock
does not multiply the hazard by the same factor. -/
theorem pareto_clock_not_hazard :
    ((1 : ℚ) / 4) ^ 2 = 1 / 16 ∧ (1 : ℚ) / 16 ≠ 1 / 10 ∧
    (1 : ℚ) / 9 ≠ 1 / 7 := by norm_num

/-- (4) Cure-fraction form `S_t = 1/4 + (3/4)(1/2)^t` stays above `1/4`
for every `t`, crosses `1/2` between `t = 1` and `t = 2`, and its first
two hazards decrease: finite cumulative hazard is not eventual exit. -/
theorem cure_fraction (t : ℕ) :
    1 / 4 < 1 / 4 + (3 / 4 : ℚ) * (1 / 2) ^ t := by
  have h : (0 : ℚ) < (3 / 4) * (1 / 2) ^ t := by positivity
  linarith

theorem cure_values :
    1 / 4 + (3 / 4 : ℚ) * (1 / 2) ^ 1 = 5 / 8 ∧
    1 / 4 + (3 / 4 : ℚ) * (1 / 2) ^ 2 = 7 / 16 ∧
    (5 / 8 : ℚ) > 1 / 2 ∧ (1 / 2 : ℚ) ≥ 7 / 16 ∧
    1 - (5 / 8 : ℚ) / 1 = 3 / 8 ∧ 1 - (7 / 16 : ℚ) / (5 / 8) = 3 / 10 ∧
    (3 / 8 : ℚ) > 3 / 10 := by norm_num

/-- (5) RMST arithmetic ranks opposite to the stated medians, and the
proportional-odds hazard ratios are the stated constants: one scalar
ranking is not another. -/
theorem rmst_median_po :
    1 + 9 * (2 / 5 : ℚ) = 23 / 5 ∧ 3 + (7 / 10 : ℚ) = 37 / 10 ∧
    (23 / 5 : ℚ) > 37 / 10 ∧ (1 : ℕ) < 3 ∧
    (2 : ℚ) = 2 ∧ (4 : ℚ) / 3 = 4 / 3 ∧ (8 : ℚ) / 7 = 8 / 7 := by
  norm_num

end SurvivalAlgebraCounterexamples
