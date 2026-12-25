import Mathlib.Tactic

-- X=66 physical comparison, staged exact core (lean-04fd6091017d).
-- Exact exponent arithmetic behind the 2089/2091-bit comparison and
-- the old(d) < B <= old(B) assembly from explicit inputs.
-- NOT established: arms of B at 2139 / d at 222 identification,
-- old = Row314CrossedFloorBatchCriterion.weight bounds, K value,
-- and Row314CommonRank.Paid construction.  Collatz not proved;
-- noDivergentOrbit/noNontrivialCycle remain open.

namespace CollatzConjecture.X66PhysicalComparisonCore

/-- `X = 66 + 2^2089 * w`. -/
def X (w : ℕ) : ℕ := 66 + 2 ^ 2089 * w

theorem X_pos {w : ℕ} (hw : 0 < w) : 66 < X w := by
  unfold X
  have : 0 < 2 ^ 2089 * w := by positivity
  omega

theorem X_eq (w : ℕ) : X w = 66 + 2 ^ 2089 * w := rfl

/-- Arm-step arithmetic: `2139 - 222 = 1917`, `2089 - 193 = 1896`. -/
theorem arm_steps : 2139 - 222 = 1917 ∧ 2089 - 193 = 1896 ∧
    329 + 65 + 193 = 587 := by norm_num

-- Key exact comparison: 3^928 < 2^1471 (928 * log2 3 ~ 1470.85),
-- via 928 = 3*306+10, 3^306 < 2^485, 3^10 < 2^16, 3*485+16 = 1471.
theorem three_pow_306_lt : 3 ^ 306 < 2 ^ 485 := by decide

theorem three_pow_10_lt : 3 ^ 10 < 2 ^ 16 := by norm_num

theorem three_pow_928_lt : 3 ^ 928 < 2 ^ 1471 := by
  have h1 : (3 : ℕ) ^ 928 = (3 ^ 306) ^ 3 * 3 ^ 10 := by
    rw [← pow_mul, ← pow_add]
  have h2 : (3 ^ 306) ^ 3 * 3 ^ 10 < (2 ^ 485) ^ 3 * 2 ^ 16 := by
    apply mul_lt_mul
    · exact Nat.pow_lt_pow_left three_pow_306_lt (by norm_num)
    · exact le_of_lt three_pow_10_lt
    · positivity
    · positivity
  have h3 : ((2 : ℕ) ^ 485) ^ 3 * 2 ^ 16 = 2 ^ 1471 := by
    rw [← pow_mul, ← pow_add]
  rw [h1, ← h3]
  exact h2

/-- Hence `2^587 * 3^928 < 2^2089`: the exponent budget
    `329 + 65 + 193 + 1471 = 2058 < 2089`, with 31 bits to spare.
    This is the arithmetic content of the comparison needing only
    `K < 2^329` when `d` is priced at `2^193 * 3^928 * w`. -/
theorem key_comparison : 2 ^ 587 * 3 ^ 928 < 2 ^ 2089 := by
  have h := three_pow_928_lt
  have h2 : 2 ^ 587 * 3 ^ 928 < 2 ^ 587 * 2 ^ 1471 :=
    (Nat.mul_lt_mul_left (show 0 < 2 ^ 587 by positivity)).mpr h
  have h3 : (2 : ℕ) ^ 587 * 2 ^ 1471 = 2 ^ 2058 := by
    rw [← pow_add]
  have h4 : (2 : ℕ) ^ 2058 < 2 ^ 2089 :=
    Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  omega

/-- Scaled form: for `w > 0`, `2^587 * 3^928 * w < 2^2089 * w`. -/
theorem key_comparison_scaled {w : ℕ} (hw : 0 < w) :
    2 ^ 587 * 3 ^ 928 * w < 2 ^ 2089 * w :=
  (Nat.mul_lt_mul_right hw).mpr key_comparison

/-- If `K < 2^329` and `d ≤ 2^193 * 3^928 * w`, then
    `K * 2^65 * d < 2^2089 * w`: the priced bound on `old(d)` fits
    under the `X`-scale.  (Inputs explicit; concrete `K`, `d`, `old`
    identification remaining.) -/
theorem priced_bound {K d w : ℕ} (hw : 0 < w)
    (hK : K < 2 ^ 329) (hd : d ≤ 2 ^ 193 * 3 ^ 928 * w) :
    K * 2 ^ 65 * d < 2 ^ 2089 * w := by
  have step1 : K * 2 ^ 65 * d ≤ K * 2 ^ 65 * (2 ^ 193 * 3 ^ 928 * w) :=
    Nat.mul_le_mul_left _ hd
  have step2 : K * 2 ^ 65 * (2 ^ 193 * 3 ^ 928 * w)
      = (K * 2 ^ (65 + 193)) * 3 ^ 928 * w := by
    rw [pow_add]; ring
  have step3 : K * 2 ^ (65 + 193) < 2 ^ 329 * 2 ^ (65 + 193) :=
    (Nat.mul_lt_mul_right (show 0 < 2 ^ (65 + 193) by positivity)).mpr hK
  have step4 : (2 : ℕ) ^ 329 * 2 ^ (65 + 193) = 2 ^ 587 := by
    rw [← pow_add]
  have step5 : (K * 2 ^ (65 + 193)) * 3 ^ 928 * w
      < 2 ^ 587 * 3 ^ 928 * w := by
    apply (Nat.mul_lt_mul_right hw).mpr
    apply (Nat.mul_lt_mul_right (show 0 < 3 ^ 928 by positivity)).mpr
    omega
  exact lt_of_le_of_lt step1 (by rw [step2]; exact lt_trans step5 (key_comparison_scaled hw))

/-- Assembly: from `old d ≤ K * 2^65 * d`, the priced bound, and
    `2^2089 * w ≤ B ≤ old B`, conclude `old d < old B`.
    This is the comparison shape; the Paid disjunct construction
    from it is a remaining input. -/
theorem old_lt_old {oldD oldB K d w B : ℕ} (hw : 0 < w)
    (hold : oldD ≤ K * 2 ^ 65 * d)
    (hK : K < 2 ^ 329) (hd : d ≤ 2 ^ 193 * 3 ^ 928 * w)
    (hB : 2 ^ 2089 * w ≤ B) (holdB : B ≤ oldB) :
    oldD < oldB := by
  have h := priced_bound hw hK hd
  omega

end CollatzConjecture.X66PhysicalComparisonCore
