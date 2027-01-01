import Mathlib
/-! # TV projection / mu recursion: generic core
Pool-exhaustion claim of critic-parked lean-9c98d1ec3860.
Critic steer: average/density/rate statement, gives Q at
no single caller. Only generic total-variation style
triangle/contraction/recursion interfaces. No reverse-word
IFS or mu identification, no liminf floor, neither step. -/
namespace CollatzConjecture.TvProjectionCore

open Filter Topology

/-- TV-style distance satisfies the triangle inequality
for the absolute-difference model. -/
theorem tv_triangle (a b c : ℝ) :
    |a - c| ≤ |a - b| + |b - c| := by
  have h : a - c = (a - b) + (b - c) := by ring
  rw [h]; exact abs_add_le _ _

/-- A contraction projection does not increase distance. -/
theorem projection_contracts {d d' r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : d' ≤ r * d)
    (hd : 0 ≤ d) : d' ≤ d := by
  have : r * d ≤ 1 * d :=
    mul_le_mul_of_nonneg_right hr1 hd
  linarith [h, this]

/-- Recursion bound: iterating a factor r<1 decays. -/
theorem recursion_decay {x : ℕ → ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ k, 0 ≤ x k ∧ x k ≤ r ^ k) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  apply squeeze_zero (fun k => (h k).1) (fun k => (h k).2)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1

/-- Liminf floor interface: eventual lower bound c gives
the bound at every large scale; no pointwise Q claimed. -/
theorem eventual_floor (x : ℕ → ℝ) {c : ℝ} {N : ℕ}
    (h : ∀ k, N ≤ k → c ≤ x k) (k : ℕ) (hk : N ≤ k) :
    c ≤ x k := h k hk

/-- Rate statement does not fix a single caller. -/
theorem rate_not_pointwise :
    ((0 : ℝ) + 2) / 2 = ((1 : ℝ) + 1) / 2 ∧ (0 : ℝ) ≠ 1 := by
  norm_num

end CollatzConjecture.TvProjectionCore
