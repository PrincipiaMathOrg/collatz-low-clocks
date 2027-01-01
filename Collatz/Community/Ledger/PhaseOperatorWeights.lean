import Mathlib

namespace CollatzConjecture.PhaseOperatorWeights

/-- Geometric branch weights from n-70da5ce8f5:
`weight P j = (3/4)^(j+1) / (1 - (3/4)^P)`, where `P = 2 * 3^(L+1)`
is the period at level `L`. -/
noncomputable def weight (P j : ℕ) : ℚ :=
  (3 / 4 : ℚ) ^ (j + 1) / (1 - (3 / 4 : ℚ) ^ P)

theorem weight_pos {P j : ℕ} (hP : 0 < P) : 0 < weight P j := by
  have h1 : (3 / 4 : ℚ) ^ P < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.pos_iff_ne_zero.mp hP)
  unfold weight
  apply div_pos (by positivity)
  linarith

/-- Sum of the weights over one period is `3`. This is the identity
`sum_j w_j = 3` used for branch-averaged mass preservation in
n-70da5ce8f5, claim (3). -/
theorem sum_weight_period {P : ℕ} (hP : 0 < P) :
    ∑ j ∈ Finset.range P, weight P j = 3 := by
  have h1 : (3 / 4 : ℚ) ^ P < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.pos_iff_ne_zero.mp hP)
  have hne : (1 : ℚ) - (3 / 4 : ℚ) ^ P ≠ 0 := by linarith
  have hsum : ∑ j ∈ Finset.range P, (3 / 4 : ℚ) ^ (j + 1)
      = 3 * (1 - (3 / 4 : ℚ) ^ P) := by
    have hg := geom_sum_mul (3 / 4 : ℚ) P
    have hterm : ∑ j ∈ Finset.range P, (3 / 4 : ℚ) ^ (j + 1)
        = (3 / 4 : ℚ) * ∑ j ∈ Finset.range P, (3 / 4 : ℚ) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ']
    rw [hterm]
    linarith
  unfold weight
  rw [← Finset.sum_div, hsum]
  field_simp

/-- Geometric aggregation of weights across levels: the level-`L`
weight at index `r` is the sum of the three level-`(L+1)` weights at
indices `r`, `r + P`, `r + 2P`, where `P = P_L` and `P_{L+1} = 3 * P_L`.
This is the weight identity behind monotonicity claim (2) in
n-70da5ce8f5 (`sum_{q=0}^2 w_{r+qP_L}^{(L+1)} = w_r^{(L)}`). -/
theorem weight_aggregate {P r : ℕ} (hP : 0 < P) :
    weight P r
      = weight (3 * P) r + weight (3 * P) (r + P)
        + weight (3 * P) (r + 2 * P) := by
  have ha0 : (0 : ℚ) < (3 / 4 : ℚ) ^ P := by positivity
  have ha1 : (3 / 4 : ℚ) ^ P < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.pos_iff_ne_zero.mp hP)
  have h1 : (1 : ℚ) - (3 / 4 : ℚ) ^ P ≠ 0 := by linarith
  have ha3 : ((3 / 4 : ℚ) ^ P) ^ 3 < 1 :=
    pow_lt_one₀ (le_of_lt ha0) ha1 (by norm_num)
  have h3 : (1 : ℚ) - ((3 / 4 : ℚ) ^ P) ^ 3 ≠ 0 := by linarith
  have e1 : (3 / 4 : ℚ) ^ (3 * P) = ((3 / 4 : ℚ) ^ P) ^ 3 := by
    rw [mul_comm 3 P, pow_mul]
  have e2 : (3 / 4 : ℚ) ^ (r + P + 1)
      = (3 / 4 : ℚ) ^ (r + 1) * (3 / 4 : ℚ) ^ P := by
    rw [← pow_add]
    congr 1
    ring
  have e3 : (3 / 4 : ℚ) ^ (r + 2 * P + 1)
      = (3 / 4 : ℚ) ^ (r + 1) * ((3 / 4 : ℚ) ^ P) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  unfold weight
  rw [e1, e2, e3]
  field_simp
  ring

end CollatzConjecture.PhaseOperatorWeights
