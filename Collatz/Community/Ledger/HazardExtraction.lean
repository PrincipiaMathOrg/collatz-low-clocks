import Mathlib

/- Hazard extraction from a survival sequence (lean-a, lean-3a120c01539b,
companion to SurvivalProductBounds lean-63069ffa9132 landed 99f440b6). Abstract algebra only:
persistence, exit0 and gamma are NOT established here. -/

namespace HazardExtraction

/-- The one-step hazard 1 - S'/S lies in [0,1) when 0 < S' ≤ S. -/
theorem hazard_mem {S S' : ℝ} (hS' : 0 < S') (hle : S' ≤ S) :
    0 ≤ 1 - S' / S ∧ 1 - S' / S < 1 := by
  have hS : 0 < S := lt_of_lt_of_le hS' hle
  constructor
  · have : S' / S ≤ 1 := by
      rw [div_le_one hS]; exact hle
    linarith
  · have : 0 < S' / S := div_pos hS' hS
    linarith

/-- Survival ratios telescope over a window. -/
theorem prod_ratio_telescope (S : ℕ → ℝ) (n : ℕ)
    (hS : ∀ i, S i ≠ 0) :
    ∏ i ∈ Finset.range n, (S (i + 1) / S i) = S n / S 0 := by
  induction n with
  | zero => simp [hS 0]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hS0 : S 0 ≠ 0 := hS 0
    have hSn : S n ≠ 0 := hS n
    field_simp

/-- Survival over a window is the product of (1 - hazard) factors,
with hazards extracted from the survival sequence itself. -/
theorem prod_one_sub_hazard (S : ℕ → ℝ) (n : ℕ)
    (hS : ∀ i, S i ≠ 0) :
    ∏ i ∈ Finset.range n, (1 - (1 - S (i + 1) / S i)) = S n / S 0 := by
  have h : ∀ i ∈ Finset.range n,
      (1 - (1 - S (i + 1) / S i)) = S (i + 1) / S i := by
    intro i _; ring
  rw [Finset.prod_congr rfl h]
  exact prod_ratio_telescope S n hS

/-- If survival is positive and nonincreasing, every extracted
hazard lies in [0,1), so SurvivalProductBounds applies. -/
theorem hazards_mem (S : ℕ → ℝ)
    (hpos : ∀ i, 0 < S i) (hmono : ∀ i, S (i + 1) ≤ S i) (i : ℕ) :
    0 ≤ 1 - S (i + 1) / S i ∧ 1 - S (i + 1) / S i < 1 :=
  hazard_mem (hpos (i + 1)) (hmono i)

/-- Exact instance: S = 1, 9/10, 18/25 gives hazards 1/10, 1/5 and
window survival 18/25. -/
theorem instances :
    1 - (9 : ℝ) / 10 / 1 = 1 / 10 ∧
    1 - (18 : ℝ) / 25 / (9 / 10) = 1 / 5 ∧
    (1 - (1 : ℝ) / 10) * (1 - 1 / 5) = 18 / 25 := by
  norm_num

#print axioms hazard_mem
#print axioms prod_ratio_telescope
#print axioms prod_one_sub_hazard
#print axioms hazards_mem
#print axioms instances

end HazardExtraction
