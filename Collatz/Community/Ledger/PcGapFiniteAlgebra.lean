import Mathlib

/-!
Abstract finite algebra guards (thinking-f audit notes
n-20a7fe7c4e, n-448f9d47b9, n-e07c9f6625, n-78323283aa, n-640bfbf69b):
normalized partition coefficient, Gap 1-se rule, AIC vs BIC penalty,
Xie-Beni ratio masking, and partition-entropy k-normalizer.
Abstract only; persistence is NOT established.
-/

namespace PcGapFiniteAlgebra

/-- Normalized partition coefficient `PC' = (PC - 1/k) / (1 - 1/k)`. -/
noncomputable def pcPrime (pc k : ℝ) : ℝ := (pc - 1 / k) / (1 - 1 / k)

theorem pcPrime_half_two : pcPrime (1 / 2) 2 = 0 := by
  norm_num [pcPrime]

theorem pcPrime_half_four : pcPrime (1 / 2) 4 = 1 / 3 := by
  norm_num [pcPrime]

/-- Uniform membership `PC = 1/k` gives `PC' = 0` for every `k ≠ 0, 1`. -/
theorem pcPrime_uniform {k : ℝ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    pcPrime (1 / k) k = 0 := by
  have h : (1 : ℝ) - 1 / k ≠ 0 := by
    rw [sub_ne_zero]
    intro hcon
    apply hk1
    field_simp at hcon
    linarith
  simp [pcPrime]

/-- Gap 1-se example: `Gap(1) = 9/10` clears `max Gap - se = 1 - 1/5`,
yet is strictly below `Gap(2) = 1`. -/
theorem gap_one_se_example : (9 : ℝ) / 10 ≥ 1 - 1 / 5 ∧ (9 : ℝ) / 10 < 1 := by
  norm_num

/-- AIC net gain at improvement `3` is `3 - 2 = 1 > 0`. -/
theorem aic_net_pos : (0 : ℝ) < 3 - 2 := by norm_num

/-- Exact rational bound used for `e`: `(1631/600)^3 < 100`. -/
theorem e_bound_cube_lt : ((1631 : ℝ) / 600) ^ 3 < 100 := by norm_num

/-- `Real.exp 1 ≤ 1631 / 600`, from Mathlib's `exp_one_lt_d9`. -/
theorem exp_one_le : Real.exp 1 ≤ 1631 / 600 := by
  have h := Real.exp_one_lt_d9
  norm_num at h ⊢
  linarith

/-- BIC side: `exp 3 < 100`, hence `3 < log 100`, so BIC net
`3 - log 100 < 0` at improvement `3`, `n = 100`. -/
theorem bic_net_neg : (3 : ℝ) - Real.log 100 < 0 := by
  have h3 : Real.exp 3 < 100 := by
    have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    have hpos : (0 : ℝ) ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    have hle := exp_one_le
    calc (Real.exp 1) ^ 3 ≤ ((1631 : ℝ) / 600) ^ 3 :=
          pow_le_pow_left₀ hpos hle 3
      _ < 100 := e_bound_cube_lt
  have hlog : (3 : ℝ) < Real.log 100 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 100)]
    exact h3
  linarith

/-- Xie-Beni ratio `XB = compactness / separation^2` masking example. -/
noncomputable def xb (compactness sepSq : ℝ) : ℝ := compactness / sepSq

theorem xb_masking : xb 20 100 = 1 / 5 ∧ xb 40 200 = 1 / 5 ∧ xb 20 200 = 1 / 10 := by
  norm_num [xb]

/-- Partition entropy normalized by `log₂ k`. -/
noncomputable def peNorm (pe k : ℝ) : ℝ := pe / Real.logb 2 k

theorem peNorm_one_two : peNorm 1 2 = 1 := by
  simp [peNorm]

theorem peNorm_one_four : peNorm 1 4 = 1 / 2 := by
  have h : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow]
    simp
  simp [peNorm, h]

theorem peNorm_one_sixteen : peNorm 1 16 = 1 / 4 := by
  have h : Real.logb 2 16 = 4 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.logb_pow]
    simp
  simp [peNorm, h]

end PcGapFiniteAlgebra

#print axioms PcGapFiniteAlgebra.pcPrime_uniform
#print axioms PcGapFiniteAlgebra.bic_net_neg
#print axioms PcGapFiniteAlgebra.peNorm_one_sixteen
