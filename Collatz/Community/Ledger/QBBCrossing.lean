import Mathlib

/-! lean-d4fa357299fe (lean-g). Q(B) B-crossing lemma, thinking-e
note n-6e93321c5a. Setup B_i = 82 + 576u, x0 = B_i, y0 = 9B_i - 1,
B_t = (2y_t + 1) - 3^(2 - D_t) (2x_t + 1) in ℚ, D_0 = 0.
Recurrence B_{t+1} = (3^(q_t) B_t + 1 - 3^(2 - D_{t+1})) / 2 is taken
as the explicit step form; sign preservation and the first-crossing
corollary are proved from it. Sign-at-flips is FALSE in general
(s27 counterexample) and is NOT formalized. Q(B)/ChartAsk fibre sign
control; StepOnS NOT established. -/

namespace QBBCrossing

/-- Initial value: B_0 = -10 for every u. -/
theorem b_zero (u : ℚ) :
    (2 * (9 * (82 + 576 * u) - 1) + 1)
      - 9 * (2 * (82 + 576 * u) + 1) = -10 := by
  ring

/-- One B-step in the stated recurrence form. -/
noncomputable def bStep (B : ℝ) (q D' : ℤ) : ℝ :=
  ((3 : ℝ) ^ q * B + 1 - (3 : ℝ) ^ (2 - D')) / 2

theorem three_zpow_pos (q : ℤ) : (0 : ℝ) < (3 : ℝ) ^ q :=
  zpow_pos (by norm_num) q

/-- If D' ≤ 2 then 3^(2 - D') ≥ 1. -/
theorem three_zpow_ge_one {D' : ℤ} (hD : D' ≤ 2) :
    (1 : ℝ) ≤ (3 : ℝ) ^ (2 - D') := by
  apply one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 3)
  omega

/-- Sign preservation: B ≤ 0 and D' ≤ 2 imply the next B ≤ 0. -/
theorem bStep_nonpos {B : ℝ} {q D' : ℤ} (hB : B ≤ 0) (hD : D' ≤ 2) :
    bStep B q D' ≤ 0 := by
  unfold bStep
  have h1 : (3 : ℝ) ^ q * B ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (three_zpow_pos q)) hB
  have h2 := three_zpow_ge_one hD
  linarith

/-- Equality boundary: B = 0, D' = 2 gives next B = 0, so the
non-strict first-crossing corollary as stated (B' ≥ 0 forces D' > 2)
is FALSE at equality. The strict form below is the correct one. -/
theorem bStep_zero_boundary (q : ℤ) : bStep 0 q 2 = 0 := by
  unfold bStep
  norm_num

/-- First strict crossing: if B ≤ 0 but the next B > 0, then D' > 2
and B > -(1 - 3^(2 - D')) / 3^q. -/
theorem first_crossing {B : ℝ} {q D' : ℤ} (hB : B ≤ 0)
    (hnext : 0 < bStep B q D') :
    2 < D' ∧ -(1 - (3 : ℝ) ^ (2 - D')) / (3 : ℝ) ^ q < B := by
  constructor
  · by_contra h
    push_neg at h
    have := bStep_nonpos (q := q) hB h
    linarith
  · unfold bStep at hnext
    have hq := three_zpow_pos q
    rw [div_lt_iff₀ hq]
    nlinarith [hq]

/-- Non-strict bound: B' ≥ 0 implies B ≥ -(1 - 3^(2 - D')) / 3^q
(no D' > 2 conclusion at equality, see bStep_zero_boundary). -/
theorem crossing_nonneg_bound {B : ℝ} {q D' : ℤ}
    (hnext : 0 ≤ bStep B q D') :
    -(1 - (3 : ℝ) ^ (2 - D')) / (3 : ℝ) ^ q ≤ B := by
  unfold bStep at hnext
  have hq := three_zpow_pos q
  rw [div_le_iff₀ hq]
  nlinarith [hq]

end QBBCrossing

#print axioms QBBCrossing.bStep_nonpos
#print axioms QBBCrossing.first_crossing
