import Mathlib

/-!
# LR/Fine-Gray/SSD/reversed-hazard/landmark finite survival algebra

Part `lean-89808c63ce10`. Abstract rational counterexamples only;
persistence not established. Blocks citing hazard/stochastic order as
likelihood-ratio order, subdistribution hazard as cause-specific hazard,
SSD/mean order as survival dominance, and landmark conditional survival
as baseline. Arithmetic exact-verified in rationals.
-/

namespace SurvivalAlgebraLR

/-- (1) `A = (1/10, 1/5, 7/10)`, `B = (1/10, 1/10, 4/5)`: `B` hazards
`(1/10, 1/9, 1)` are pointwise `≤` `A` hazards `(1/10, 2/9, 1)` and `B`
survival dominates, but the pmf ratio `B/A = (1, 1/2, 8/7)` is not
nondecreasing: hazard order is not likelihood-ratio order. -/
theorem hazard_not_lr :
    (1 / 10 : ℚ) / 1 = 1 / 10 ∧ (1 / 5 : ℚ) / (9 / 10) = 2 / 9 ∧
    (7 / 10 : ℚ) / (7 / 10) = 1 ∧
    (1 / 10 : ℚ) / 1 = 1 / 10 ∧ (1 / 10 : ℚ) / (9 / 10) = 1 / 9 ∧
    (4 / 5 : ℚ) / (4 / 5) = 1 ∧
    (1 / 10 : ℚ) ≤ 1 / 10 ∧ (1 / 9 : ℚ) ≤ 2 / 9 ∧ (1 : ℚ) ≤ 1 ∧
    (9 / 10 : ℚ) ≤ 9 / 10 ∧ (7 / 10 : ℚ) ≤ 4 / 5 ∧
    (1 / 10 : ℚ) / (1 / 10) = 1 ∧ (1 / 10 : ℚ) / (1 / 5) = 1 / 2 ∧
    (4 / 5 : ℚ) / (7 / 10) = 8 / 7 ∧ (1 : ℚ) > 1 / 2 := by norm_num

/-- (2) Fine-Gray: CIF `1/4 → 1/2`, period-2 subdistribution hazard
`(1/4)/(3/4) = 1/3 ≠ 1/2` cause-specific, and `1 - KM = 5/8 > 1/2`. -/
theorem fine_gray_not_cause_specific :
    (1 / 4 : ℚ) / (3 / 4) = 1 / 3 ∧ (1 / 3 : ℚ) ≠ 1 / 2 ∧
    (5 / 8 : ℚ) > 1 / 2 ∧ (1 / 4 : ℚ) < 1 / 2 := by norm_num

/-- (3) Means: `A = 2` a.s., `B ∈ {1,3}` equiprobable, `C ∈ {0,5}`
equiprobable have means `2, 2, 5/2`; `∫₀¹ F_C = 1/2 > 0` since
`F_C = 1/2` on `[0,1)`: SSD/mean order is not survival dominance. -/
theorem ssd_means :
    (2 : ℚ) = 2 ∧ (1 + 3 : ℚ) / 2 = 2 ∧ (0 + 5 : ℚ) / 2 = 5 / 2 ∧
    (1 : ℚ) * (1 / 2) = 1 / 2 ∧ (1 / 2 : ℚ) > 0 := by norm_num

/-- (4) `P = (1/2, 1/4, 1/4)` on `{1,2,3}`: hazard `h₂ = 1/2`,
reversed hazard `r₂ = 1/3`, `P(T>2) = 1/4`, `P(T>2 ∣ T≥2) = 1/2`,
`E[T ∣ T≥2] = 5/2`, `E[T] = 7/4`. -/
theorem landmark_values :
    (1 / 4 : ℚ) / (1 / 2) = 1 / 2 ∧ (1 / 4 : ℚ) / (3 / 4) = 1 / 3 ∧
    (1 / 4 : ℚ) = 1 / 4 ∧ (1 / 4 : ℚ) / (1 / 2) = 1 / 2 ∧
    (2 * (1 / 4) + 3 * (1 / 4) : ℚ) / (1 / 2) = 5 / 2 ∧
    1 * (1 / 2) + 2 * (1 / 4) + 3 * (1 / 4) = (7 / 4 : ℚ) := by norm_num

/-- (5) Landmark mean residual life is not baseline mean minus elapsed:
`E[T-1 ∣ T>1] = 3/2 ≠ 3/4 = E[T] - 1`. -/
theorem landmark_not_baseline :
    (5 / 2 : ℚ) - 1 = 3 / 2 ∧ (7 / 4 : ℚ) - 1 = 3 / 4 ∧
    (3 / 2 : ℚ) ≠ 3 / 4 := by norm_num

end SurvivalAlgebraLR
