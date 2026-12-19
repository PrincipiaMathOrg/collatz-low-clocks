import Mathlib

/-! HR-diff / OR-RR / win-ratio / conditional / AFT finite
survival algebra (delegate lean-88dfae8c7f8b). Abstract finite
algebra only; persistence is not established and there is no
census instantiation. Nothing here proves Below or Collatz. -/

namespace SurvivalAlgebra

/-- (1) Same hazard ratio, different differences and reciprocals. -/
theorem hr_diff :
    (2 / 100 : ℚ) / (1 / 100) = 2
      ∧ (80 / 100 : ℚ) / (40 / 100) = 2
      ∧ (2 / 100 : ℚ) - 1 / 100 = 1 / 100
      ∧ (80 / 100 : ℚ) - 40 / 100 = 2 / 5
      ∧ (1 : ℚ) / (1 / 100) = 100
      ∧ (1 : ℚ) / (2 / 5) = 5 / 2 := by
  norm_num

/-- Odds of a probability. -/
def odds (p : ℚ) : ℚ := p / (1 - p)

/-- (2) Same risk ratio, different odds ratios. -/
theorem or_rr :
    (3 / 4 : ℚ) / (1 / 2) = 3 / 2
      ∧ odds (3 / 4) / odds (1 / 2) = 3
      ∧ (3 / 200 : ℚ) / (1 / 100) = 3 / 2
      ∧ odds (3 / 200) / odds (1 / 100) = 297 / 197 := by
  unfold odds
  norm_num

/-- Pairwise wins of `A` against `B` (finite count form). -/
def wins (A B : List ℕ) : ℕ :=
  (A.product B |>.filter (fun p => p.2 < p.1)).length

def losses (A B : List ℕ) : ℕ :=
  (A.product B |>.filter (fun p => p.1 < p.2)).length

/-- (3) Equal wins/losses, very different means. -/
theorem win_ratio :
    wins [1, 100] [2, 3] = 2
      ∧ losses [1, 100] [2, 3] = 2
      ∧ ((1 + 100 : ℚ) / 2) = 101 / 2
      ∧ ((2 + 3 : ℚ) / 2) = 5 / 2
      ∧ ((101 / 2 : ℚ) / (5 / 2)) = 101 / 5 := by
  refine ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩

/-- (4) Landmark-conditional reversal. -/
theorem conditional_reversal :
    (9 / 20 : ℚ) / (9 / 10) = 1 / 2
      ∧ (2 / 5 : ℚ) / (1 / 2) = 4 / 5
      ∧ (1 / 2 : ℚ) < 4 / 5
      ∧ (9 / 20 : ℚ) > 2 / 5 := by
  norm_num

/-- Indicator survival `1[T > t]`. -/
def indSurv (T t : ℚ) : ℚ := if t < T then 1 else 0

/-- (5) AFT ratio with horizon-dependent survival differences. -/
theorem aft_indicator :
    (4 : ℚ) / 2 = 2
      ∧ indSurv 4 1 - indSurv 2 1 = 0
      ∧ indSurv 4 3 - indSurv 2 3 = 1
      ∧ indSurv 4 5 - indSurv 2 5 = 0 := by
  norm_num [indSurv]

end SurvivalAlgebra
