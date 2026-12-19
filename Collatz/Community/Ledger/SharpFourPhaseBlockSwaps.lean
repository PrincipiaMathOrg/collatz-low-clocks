import Mathlib

/- Q(B) 4-phase optimality, STAGE 3: block-level swap signs
(lean-a1ad7c370e95 sharp c, thinking-e). Abstract exact arithmetic
only: swapping whole blocks A^a, C^g, D^d, E^e (affine parameters
((1/2)^a,-2), ((1/2)^g,c), ((3/2)^d,-c), ((3/2)^e,2)) changes the
value by (1-P1)*(P2-1)*(f1-f2), independent of x. For positive
counts and 0 < c < 1 (sharp regime included) the improving orders
are A before C, C before D, D before E, while A before D, A before
E, C before E are losses against their swaps. Consolidation to a
single 4-phase form, the optimality statement, and any Q(B)/
ChartAsk or Collatz conclusion are NOT established here. -/

namespace SharpFourPhaseBlockSwaps

def aff (P f x : ℝ) : ℝ := P * x + (1 - P) * f

theorem swap_diff (P₁ f₁ P₂ f₂ x : ℝ) :
    aff P₂ f₂ (aff P₁ f₁ x) - aff P₁ f₁ (aff P₂ f₂ x)
      = (1 - P₁) * (P₂ - 1) * (f₁ - f₂) := by
  unfold aff
  ring

theorem half_pow_lt_one {n : ℕ} (hn : 1 ≤ n) : (1 / 2 : ℝ) ^ n < 1 := by
  apply pow_lt_one₀ (by norm_num) (by norm_num)
  omega

theorem three_half_pow_gt_one {n : ℕ} (hn : 1 ≤ n) :
    1 < (3 / 2 : ℝ) ^ n := by
  apply one_lt_pow₀ (by norm_num)
  omega

theorem block_swap_signs (c x : ℝ) (hc : 0 < c) (hc1 : c < 1)
    {a g d e : ℕ} (ha : 1 ≤ a) (hg : 1 ≤ g) (hd : 1 ≤ d) (he : 1 ≤ e) :
    0 < aff ((1 / 2) ^ g) c (aff ((1 / 2) ^ a) (-2) x)
        - aff ((1 / 2) ^ a) (-2) (aff ((1 / 2) ^ g) c x)
    ∧ aff ((3 / 2) ^ d) (-c) (aff ((1 / 2) ^ a) (-2) x)
        - aff ((1 / 2) ^ a) (-2) (aff ((3 / 2) ^ d) (-c) x) < 0
    ∧ aff ((3 / 2) ^ e) 2 (aff ((1 / 2) ^ a) (-2) x)
        - aff ((1 / 2) ^ a) (-2) (aff ((3 / 2) ^ e) 2 x) < 0
    ∧ 0 < aff ((3 / 2) ^ d) (-c) (aff ((1 / 2) ^ g) c x)
        - aff ((1 / 2) ^ g) c (aff ((3 / 2) ^ d) (-c) x)
    ∧ aff ((3 / 2) ^ e) 2 (aff ((1 / 2) ^ g) c x)
        - aff ((1 / 2) ^ g) c (aff ((3 / 2) ^ e) 2 x) < 0
    ∧ 0 < aff ((3 / 2) ^ e) 2 (aff ((3 / 2) ^ d) (-c) x)
        - aff ((3 / 2) ^ d) (-c) (aff ((3 / 2) ^ e) 2 x) := by
  have hA := half_pow_lt_one ha
  have hC := half_pow_lt_one hg
  have hD := three_half_pow_gt_one hd
  have hE := three_half_pow_gt_one he
  have hAp : (0 : ℝ) < (1 / 2) ^ a := by positivity
  have hCp : (0 : ℝ) < (1 / 2) ^ g := by positivity
  rw [swap_diff, swap_diff, swap_diff, swap_diff, swap_diff, swap_diff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
  · exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
  · exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
  · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
  · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
end SharpFourPhaseBlockSwaps
