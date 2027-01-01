import Mathlib

/-! [lean-c] Stage1 for lean-febf58d527c2: CDEA gap definitions
(DA = ACDE-CDEA, DD = DEAC-CDEA, DM = EACD-CDEA in the run57
parametrisation X=2^-a, Y=2^-(s+delta), U=(3/2)^d, V=(3/2)^s,
P=(3/2)^a), the weighted identity, its max>=0 corollary, affine-in-c
forms, and exact ordering of the delta=4..9 thresholds.
Full delta=4..9 components / winning-set equality NOT established. -/
namespace CollatzConjecture.CdeaGap

noncomputable def gapA (X Y U V c : ℝ) : ℝ :=
  (1 - X) * (V * U * (2 * c - Y * (c + 2)) - V * (c + 2) + 4)

noncomputable def gapD (X Y U V c : ℝ) : ℝ :=
  (1 - Y) * ((c + 2) - 4 * X + V * X * ((c + 2) - 2 * c * U))

noncomputable def gapM (X U V P c : ℝ) : ℝ :=
  (1 - X) * (2 * c * (V * U) + 4) - (c + 2) * V * (P - X)

theorem weighted_identity {X Y U V c : ℝ} (hX : X ≠ 1) (hY : Y ≠ 1) :
    X * gapA X Y U V c / (1 - X) + gapD X Y U V c / (1 - Y)
      = (c + 2) * (1 - X * U * V * Y) := by
  unfold gapA gapD
  field_simp
  ring

theorem max_gap_nonneg {X Y U V c : ℝ} (hX0 : 0 ≤ X) (hX1 : X < 1)
    (hY1 : Y < 1) (hc : 0 ≤ c + 2) (hprod : X * U * V * Y ≤ 1) :
    0 ≤ max (gapA X Y U V c) (gapD X Y U V c) := by
  by_contra h
  push_neg at h
  have hA : gapA X Y U V c < 0 := lt_of_le_of_lt (le_max_left _ _) h
  have hD : gapD X Y U V c < 0 := lt_of_le_of_lt (le_max_right _ _) h
  have hid := weighted_identity (X := X) (Y := Y) (U := U) (V := V) (c := c)
    (ne_of_lt hX1) (ne_of_lt hY1)
  have h1 : X * gapA X Y U V c / (1 - X) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt (sub_pos.mpr hX1))
    exact mul_nonpos_of_nonneg_of_nonpos hX0 (le_of_lt hA)
  have h2 : gapD X Y U V c / (1 - Y) < 0 :=
    div_neg_of_neg_of_pos hD (sub_pos.mpr hY1)
  have hrhs : 0 ≤ (c + 2) * (1 - X * U * V * Y) :=
    mul_nonneg hc (by linarith)
  linarith

theorem gapA_affine (X Y U V c : ℝ) :
    gapA X Y U V c
      = (1 - X) * (-2 * Y * (V * U) - 2 * V + 4)
        + c * ((1 - X) * (V * U * (2 - Y) - V)) := by
  unfold gapA; ring

theorem gapD_affine (X Y U V c : ℝ) :
    gapD X Y U V c
      = (1 - Y) * (2 - 4 * X + 2 * V * X)
        + c * ((1 - Y) * (1 + V * X * (1 - 2 * U))) := by
  unfold gapD; ring

theorem gapM_affine (X U V P c : ℝ) :
    gapM X U V P c
      = ((1 - X) * 4 - 2 * V * (P - X))
        + c * ((1 - X) * (2 * (V * U)) - V * (P - X)) := by
  unfold gapM; ring

theorem thr4_9_decreasing :
    (5242880 : ℚ) / 10455634611 < 2592958390 / 2377941263397 ∧
    (2592958390 : ℚ) / 2377941263397 < 131072 / 77366133 ∧
    (131072 : ℚ) / 77366133 < 32768 / 8579853 ∧
    (32768 : ℚ) / 8579853 < 8192 / 949221 ∧
    (8192 : ℚ) / 949221 < 1193954 / 66903183 := by
  norm_num

end CollatzConjecture.CdeaGap
