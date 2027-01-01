import Mathlib
import Collatz.Community.Ledger.CdeaGapWeightedIdentity

/-! [lean-c] Stage2 for lean-febf58d527c2: necessary condition for
strict CDEA winning (both gaps negative forces X*U*V*Y > 1) and a
DM-tail sufficient condition in U. Full delta=4..9 components /
winning-set equality NOT established. -/
namespace CollatzConjecture.CdeaGap

theorem prod_gt_one_of_gaps_neg {X Y U V c : ℝ} (hX0 : 0 < X)
    (hX1 : X < 1) (hY1 : Y < 1) (hc : 0 < c + 2)
    (hA : gapA X Y U V c < 0) (hD : gapD X Y U V c < 0) :
    1 < X * U * V * Y := by
  by_contra h
  push_neg at h
  have hmax := max_gap_nonneg (le_of_lt hX0) hX1 hY1 (le_of_lt hc) h
  have : max (gapA X Y U V c) (gapD X Y U V c) < 0 :=
    max_lt_iff.mpr ⟨hA, hD⟩
  linarith

theorem gapM_nonneg_of_large_U {X U V P c : ℝ} (hX1 : X ≤ 1)
    (hV : 0 ≤ V)
    (hU : (c + 2) * (P - X) ≤ 2 * c * (1 - X) * U) :
    0 ≤ gapM X U V P c := by
  unfold gapM
  have h := mul_le_mul_of_nonneg_left hU hV
  nlinarith [h, mul_nonneg (sub_nonneg.mpr hX1) (show (0:ℝ) ≤ 4 by norm_num)]

theorem gapM_nonneg_of_tail {a d s : ℕ} {c : ℝ} (hc : 0 < c)
    (hU : (c + 2) * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)
      ≤ 2 * c * (1 - (1 / 2 : ℝ) ^ a) * (3 / 2) ^ d) :
    0 ≤ gapM ((1 / 2) ^ a) ((3 / 2) ^ d) ((3 / 2) ^ s) ((3 / 2) ^ a) c := by
  apply gapM_nonneg_of_large_U _ (by positivity) hU
  have : (1 / 2 : ℝ) ^ a ≤ 1 := by
    apply pow_le_one₀ (by norm_num) (by norm_num)
  exact this

end CollatzConjecture.CdeaGap
