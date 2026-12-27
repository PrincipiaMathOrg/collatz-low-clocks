import Mathlib

/- Word-pair profile geometric factor (lean-ccb391e4363a stage 3).
Abstract exact arithmetic only. Established here:
(1) Geometric sum: sum_{j<n} (2/3)^j = 3 * (1 - (2/3)^n) over reals.
(2) Profile factor positivity threshold: 2 <= n implies
    0 < 1 - 2 * (2/3)^n (sharp: at n = 1 the factor is -1/3 < 0).
(3) Consumer corollary: if 3^d * (1 - 2*(2/3)^(oa+d)) <= X
    (the stage-2 conclusion shape, as explicit hypothesis) and
    2 <= oa + d, then 0 < X.
NOT established: word/C(w) definitions, position bounds, derivation
of the profile bounds, truncation class transfer, suffix v3 bounds,
clock identification, mu/Gamma. -/

namespace WordPairStage3

theorem geom_sum_two_thirds (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 / 3 : ℝ) ^ j = 3 * (1 - (2 / 3 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem profile_factor_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < 1 - 2 * (2 / 3 : ℝ) ^ n := by
  have hle : (2 / 3 : ℝ) ^ n ≤ (2 / 3 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  norm_num at hle ⊢
  linarith

theorem profile_factor_one_neg :
    1 - 2 * (2 / 3 : ℝ) ^ 1 < 0 := by norm_num

theorem consumer_pos {X : ℝ} {oa d : ℕ} (h : 2 ≤ oa + d)
    (hX : 3 ^ d * (1 - 2 * (2 / 3 : ℝ) ^ (oa + d)) ≤ X) :
    0 < X := by
  have hpos := profile_factor_pos h
  have h3d : (0 : ℝ) < 3 ^ d := by positivity
  have := mul_pos h3d hpos
  linarith

end WordPairStage3
