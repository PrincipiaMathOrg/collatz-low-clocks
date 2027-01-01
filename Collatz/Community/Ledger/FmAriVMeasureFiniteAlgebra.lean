import Mathlib

/- FM/RR/SMC/ARI/V-measure/BCubed/Hamann finite algebra
(lean-6d5724b0344e, thinking-f n-c2f58917b5/n-317f63f1f7/
n-21ee1c2590/n-cec96f6593/n-a830d9e225). FLAG: source fixture
a=5,b=15,c=0 with universe N=25 forces d=5, so SMC=(a+d)/N=2/5
(not claimed 1/5) and Hamann=-1/5 (not claimed -2/5); claimed
values count 5 phantom TN in the denominator only. Consistent
d=5, padded d=80 values are formalized instead, with the claimed
values shown unequal. ARI/V/BCubed fixtures check as stated.
Abstract only; persistence NOT established. -/

namespace FmAriVMeasureFiniteAlgebra

/-- Consistent nested fixture a=5,b=15,c=0,d=5 (N=25), and after
padding 75 TN (d=80, N=100): FM^2, RR, SMC, Jaccard, Braun-Blanquet,
Simpson. -/
theorem nested_fixture :
    (5 : ℚ) / 5 * (5 / 20) = 1 / 4
      ∧ (5 : ℚ) / 25 = 1 / 5
      ∧ (5 + 5 : ℚ) / 25 = 2 / 5
      ∧ (5 : ℚ) / (5 + 15 + 0) = 1 / 4
      ∧ (5 : ℚ) / 20 = 1 / 4
      ∧ (5 : ℚ) / 5 = 1
      ∧ (5 + 80 : ℚ) / 100 = 17 / 20
      ∧ (5 : ℚ) / 100 = 1 / 20 := by
  norm_num

/-- The claimed SMC/Hamann values are inconsistent with a+b+c+d=N. -/
theorem claimed_values_inconsistent :
    (5 + 15 + 0 + 5 : ℚ) = 25
      ∧ (5 + 5 : ℚ) / 25 ≠ 1 / 5
      ∧ ((5 + 5) - (15 + 0) : ℚ) / 25 ≠ -2 / 5
      ∧ (5 + 80 : ℚ) / 100 ≠ 4 / 5
      ∧ ((5 + 80) - (15 + 0) : ℚ) / 100 ≠ 13 / 20 := by
  norm_num

/-- SS1 (TN-free), SS2, Rogers-Tanimoto, Hamann, consistent d. -/
theorem ss_rt_hamann_fixture :
    (5 : ℚ) / (5 + 2 * 15 + 2 * 0) = 1 / 7
      ∧ (2 * 5 + 2 * 80 : ℚ) / (2 * 5 + 15 + 0 + 2 * 80) = 34 / 37
      ∧ (5 + 80 : ℚ) / (5 + 2 * 15 + 2 * 0 + 80) = 17 / 23
      ∧ (5 + 5 : ℚ) / (5 + 2 * 15 + 2 * 0 + 5) = 1 / 4
      ∧ ((5 + 5) - (15 + 0) : ℚ) / 25 = -1 / 5
      ∧ ((5 + 80) - (15 + 0) : ℚ) / 100 = 7 / 10 := by
  norm_num

/-- SMC strictly increases under TN padding when a < a+b+c
(generic): padding alone inflates SMC toward 1. -/
theorem smc_padding_increases (a s d₁ d₂ : ℚ) (has : a < s)
    (hd : d₁ < d₂) (h1 : 0 < s + d₁) (h2 : 0 < s + d₂) :
    (a + d₁) / (s + d₁) < (a + d₂) / (s + d₂) := by
  rw [div_lt_iff₀ h1, div_mul_eq_mul_div, lt_div_iff₀ h2]
  nlinarith [mul_lt_mul_of_pos_right hd (sub_pos.mpr has)]

/-- ARI/Rand/Mirkin/purity fixture [[8,2],[2,8]] and skewed purity. -/
theorem ari_fixture :
    (58 - 810 / 19 : ℚ) / (90 - 810 / 19) = 73 / 225
      ∧ (126 : ℚ) / 190 = 63 / 95
      ∧ (190 : ℚ) - 126 = 64
      ∧ (16 : ℚ) / 20 = 4 / 5
      ∧ (19 : ℚ) / 20 = 19 / 20
      ∧ (18 : ℚ) / 20 = 9 / 10
      ∧ (73 : ℚ) / 225 < 63 / 95 := by
  norm_num

/-- V-measure fixture and direction symmetry (generic). -/
theorem vmeasure_fixture :
    (2 * (1 / 2) * 1 : ℚ) / (1 / 2 + 1) = 2 / 3
      ∧ (2 * 1 * (1 / 2) : ℚ) / (1 + 1 / 2) = 2 / 3
      ∧ (2 : ℚ) + 1 - 2 * 1 = 1
      ∧ (2 : ℚ) / 3 < 3 / 4 := by
  norm_num

theorem vmeasure_symm (h c : ℚ) :
    2 * h * c / (h + c) = 2 * c * h / (c + h) := by
  rw [add_comm h c]
  ring_nf

/-- BCubed per-item averages fixture. -/
theorem bcubed_fixture :
    ((1 + 1 + 1 / 2 + 1 / 2 : ℚ) / 4) = 3 / 4
      ∧ ((2 / 3 + 2 / 3 + 1 / 3 + 1 : ℚ) / 4) = 2 / 3
      ∧ (2 * (3 / 4) * (2 / 3) : ℚ) / (3 / 4 + 2 / 3) = 12 / 17 := by
  norm_num

end FmAriVMeasureFiniteAlgebra
