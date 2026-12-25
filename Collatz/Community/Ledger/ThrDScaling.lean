import Mathlib

/-! [lean-c] Stage 26 draft for lean-18a4a177c455: scaling glue
for feeding the dispatch hcase.  Normalized bounds divide by a
positive scale (paper: 2^delta) to give unnormalized root bounds;
and V*X*(P-1) ≤ 1-X with X=(1/2)^a, P=(3/2)^a is the paper's
V*(P-1) ≤ 2^a-1 condition.  Case analysis itself is a later
stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDScaling

theorem min_le_thr_of_normalized {cA cM thr AN thrN scale : ℝ}
    (hscale : 0 < scale) (hcA : cA = AN / scale) (hthr : thr = thrN / scale)
    (h : AN ≤ thrN) : min cA cM ≤ thr := by
  apply le_trans (min_le_left cA cM)
  rw [hcA, hthr]
  gcongr

theorem root_cond_iff (a : ℕ) (V : ℝ) :
    V * (1 / 2 : ℝ) ^ a * ((3 / 2) ^ a - 1) ≤ 1 - (1 / 2) ^ a
      ↔ V * ((3 / 2 : ℝ) ^ a - 1) ≤ 2 ^ a - 1 := by
  have hX : (0 : ℝ) < (1 / 2) ^ a := by positivity
  have h2a : (2 : ℝ) ^ a * (1 / 2) ^ a = 1 := by
    rw [← mul_pow]; norm_num
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (pow_pos (show (0:ℝ) < 2 by norm_num) a))
    have e1 : (2 : ℝ) ^ a * (V * (1 / 2) ^ a * ((3 / 2) ^ a - 1))
        = V * ((3 / 2) ^ a - 1) := by
      have : (2 : ℝ) ^ a * (V * (1 / 2) ^ a * ((3 / 2) ^ a - 1))
          = V * ((3 / 2) ^ a - 1) * ((2 : ℝ) ^ a * (1 / 2) ^ a) := by ring
      rw [this, h2a]; ring
    have e2 : (2 : ℝ) ^ a * (1 - (1 / 2 : ℝ) ^ a) = 2 ^ a - 1 := by
      have : (2 : ℝ) ^ a * (1 - (1 / 2 : ℝ) ^ a)
          = 2 ^ a - (2 : ℝ) ^ a * (1 / 2) ^ a := by ring
      rw [this, h2a]
    rw [e1, e2] at hmul
    exact hmul
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hX)
    have e1 : (1 / 2 : ℝ) ^ a * (V * ((3 / 2) ^ a - 1))
        = V * (1 / 2) ^ a * ((3 / 2) ^ a - 1) := by ring
    have e2 : (1 / 2 : ℝ) ^ a * ((2 : ℝ) ^ a - 1) = 1 - (1 / 2) ^ a := by
      have h2a' : (1 / 2 : ℝ) ^ a * (2 : ℝ) ^ a = 1 := by
        rw [← mul_pow]; norm_num
      have : (1 / 2 : ℝ) ^ a * ((2 : ℝ) ^ a - 1)
          = (1 / 2) ^ a * (2 : ℝ) ^ a - (1 / 2) ^ a := by ring
      rw [this, h2a']
    rw [e1, e2] at hmul
    exact hmul

end CollatzConjecture.ThrDScaling
