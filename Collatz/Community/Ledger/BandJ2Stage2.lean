import Mathlib

/-! Stage 2 for lean-282e40ac071f (lean-d; stage1 BandJ2Stage1 landed 5549dd9b): DEAC slope negativity at alpha>=T/2, all i, pairs except (1,1). Slope_i(alpha)=alpha*p_i+(1-Yp_i), p_i from run51 params. Exact table; redundancy/band table NOT established. -/
namespace BandJ2Stage2

theorem slope_neg_1_2_0 {alpha : ℝ} (h : (12/25 : ℝ) ≤ alpha) : alpha * (-19/12) + (0) < 0 := by nlinarith
theorem slope_neg_1_2_1 {alpha : ℝ} (h : (12/25 : ℝ) ≤ alpha) : alpha * (-7/4) + (1/2) < 0 := by nlinarith
theorem slope_neg_1_2_2 {alpha : ℝ} (h : (12/25 : ℝ) ≤ alpha) : alpha * (-2) + (3/4) < 0 := by nlinarith
theorem slope_neg_1_2_3 {alpha : ℝ} (h : (12/25 : ℝ) ≤ alpha) : alpha * (-19/8) + (7/8) < 0 := by nlinarith
theorem slope_neg_1_3_0 {alpha : ℝ} (h : (24/59 : ℝ) ≤ alpha) : alpha * (-65/24) + (0) < 0 := by nlinarith
theorem slope_neg_1_3_1 {alpha : ℝ} (h : (24/59 : ℝ) ≤ alpha) : alpha * (-23/8) + (1/2) < 0 := by nlinarith
theorem slope_neg_1_3_2 {alpha : ℝ} (h : (24/59 : ℝ) ≤ alpha) : alpha * (-25/8) + (3/4) < 0 := by nlinarith
theorem slope_neg_1_3_3 {alpha : ℝ} (h : (24/59 : ℝ) ≤ alpha) : alpha * (-7/2) + (7/8) < 0 := by nlinarith
theorem slope_neg_1_3_4 {alpha : ℝ} (h : (24/59 : ℝ) ≤ alpha) : alpha * (-65/16) + (15/16) < 0 := by nlinarith
theorem slope_neg_1_4_0 {alpha : ℝ} (h : (48/145 : ℝ) ≤ alpha) : alpha * (-211/48) + (0) < 0 := by nlinarith
theorem slope_neg_1_4_1 {alpha : ℝ} (h : (48/145 : ℝ) ≤ alpha) : alpha * (-73/16) + (1/2) < 0 := by nlinarith
theorem slope_neg_1_4_2 {alpha : ℝ} (h : (48/145 : ℝ) ≤ alpha) : alpha * (-77/16) + (3/4) < 0 := by nlinarith
theorem slope_neg_1_4_3 {alpha : ℝ} (h : (48/145 : ℝ) ≤ alpha) : alpha * (-83/16) + (7/8) < 0 := by nlinarith
theorem slope_neg_1_4_4 {alpha : ℝ} (h : (48/145 : ℝ) ≤ alpha) : alpha * (-23/4) + (15/16) < 0 := by nlinarith
theorem slope_neg_1_4_5 {alpha : ℝ} (h : (48/145 : ℝ) ≤ alpha) : alpha * (-211/32) + (31/32) < 0 := by nlinarith
theorem slope_neg_2_1_0 {alpha : ℝ} (h : (4/3 : ℝ) ≤ alpha) : alpha * (-49/36) + (0) < 0 := by nlinarith
theorem slope_neg_2_1_1 {alpha : ℝ} (h : (4/3 : ℝ) ≤ alpha) : alpha * (-17/12) + (1/2) < 0 := by nlinarith
theorem slope_neg_2_1_2 {alpha : ℝ} (h : (4/3 : ℝ) ≤ alpha) : alpha * (-3/2) + (3/4) < 0 := by nlinarith
theorem slope_neg_2_1_3 {alpha : ℝ} (h : (4/3 : ℝ) ≤ alpha) : alpha * (-13/8) + (7/8) < 0 := by nlinarith
theorem slope_neg_2_2_0 {alpha : ℝ} (h : (8/9 : ℝ) ≤ alpha) : alpha * (-179/72) + (0) < 0 := by nlinarith
theorem slope_neg_2_2_1 {alpha : ℝ} (h : (8/9 : ℝ) ≤ alpha) : alpha * (-61/24) + (1/2) < 0 := by nlinarith
theorem slope_neg_2_2_2 {alpha : ℝ} (h : (8/9 : ℝ) ≤ alpha) : alpha * (-21/8) + (3/4) < 0 := by nlinarith
theorem slope_neg_2_2_3 {alpha : ℝ} (h : (8/9 : ℝ) ≤ alpha) : alpha * (-11/4) + (7/8) < 0 := by nlinarith
theorem slope_neg_2_2_4 {alpha : ℝ} (h : (8/9 : ℝ) ≤ alpha) : alpha * (-47/16) + (15/16) < 0 := by nlinarith
theorem slope_neg_2_3_0 {alpha : ℝ} (h : (16/27 : ℝ) ≤ alpha) : alpha * (-601/144) + (0) < 0 := by nlinarith
theorem slope_neg_2_3_1 {alpha : ℝ} (h : (16/27 : ℝ) ≤ alpha) : alpha * (-203/48) + (1/2) < 0 := by nlinarith
theorem slope_neg_2_3_2 {alpha : ℝ} (h : (16/27 : ℝ) ≤ alpha) : alpha * (-69/16) + (3/4) < 0 := by nlinarith
theorem slope_neg_2_3_3 {alpha : ℝ} (h : (16/27 : ℝ) ≤ alpha) : alpha * (-71/16) + (7/8) < 0 := by nlinarith
theorem slope_neg_2_3_4 {alpha : ℝ} (h : (16/27 : ℝ) ≤ alpha) : alpha * (-37/8) + (15/16) < 0 := by nlinarith
theorem slope_neg_2_3_5 {alpha : ℝ} (h : (16/27 : ℝ) ≤ alpha) : alpha * (-157/32) + (31/32) < 0 := by nlinarith
theorem slope_neg_3_2_0 {alpha : ℝ} (h : (144/61 : ℝ) ≤ alpha) : alpha * (-1285/432) + (0) < 0 := by nlinarith
theorem slope_neg_3_2_1 {alpha : ℝ} (h : (144/61 : ℝ) ≤ alpha) : alpha * (-431/144) + (1/2) < 0 := by nlinarith
theorem slope_neg_3_2_2 {alpha : ℝ} (h : (144/61 : ℝ) ≤ alpha) : alpha * (-145/48) + (3/4) < 0 := by nlinarith
theorem slope_neg_3_2_3 {alpha : ℝ} (h : (144/61 : ℝ) ≤ alpha) : alpha * (-49/16) + (7/8) < 0 := by nlinarith
theorem slope_neg_3_2_4 {alpha : ℝ} (h : (144/61 : ℝ) ≤ alpha) : alpha * (-25/8) + (15/16) < 0 := by nlinarith
theorem slope_neg_3_2_5 {alpha : ℝ} (h : (144/61 : ℝ) ≤ alpha) : alpha * (-103/32) + (31/32) < 0 := by nlinarith

theorem acde_denom_pos_1_2_0 : (0:ℝ) < (19/8) + (3/4) * (-19/8) := by norm_num
theorem acde_denom_pos_1_2_1 : (0:ℝ) < (19/8) + (1/2) * (-19/8) := by norm_num
theorem acde_denom_pos_1_2_2 : (0:ℝ) < (13/8) + (1/3) * (-19/8) := by norm_num
theorem acde_denom_pos_1_2_3 : (0:ℝ) < (7/8) + (2/9) * (-19/8) := by norm_num
theorem acde_denom_pos_1_3_0 : (0:ℝ) < (65/16) + (3/4) * (-65/16) := by norm_num
theorem acde_denom_pos_1_3_1 : (0:ℝ) < (65/16) + (1/2) * (-65/16) := by norm_num
theorem acde_denom_pos_1_3_2 : (0:ℝ) < (47/16) + (1/3) * (-65/16) := by norm_num
theorem acde_denom_pos_1_3_3 : (0:ℝ) < (29/16) + (2/9) * (-65/16) := by norm_num
theorem acde_denom_pos_1_3_4 : (0:ℝ) < (15/16) + (4/27) * (-65/16) := by norm_num
theorem acde_denom_pos_1_4_0 : (0:ℝ) < (211/32) + (3/16) * (-211/32) := by norm_num
theorem acde_denom_pos_1_4_1 : (0:ℝ) < (211/32) + (1/8) * (-211/32) := by norm_num
theorem acde_denom_pos_1_4_2 : (0:ℝ) < (157/32) + (1/12) * (-211/32) := by norm_num
theorem acde_denom_pos_1_4_3 : (0:ℝ) < (103/32) + (1/18) * (-211/32) := by norm_num
theorem acde_denom_pos_1_4_4 : (0:ℝ) < (61/32) + (1/27) * (-211/32) := by norm_num
theorem acde_denom_pos_1_4_5 : (0:ℝ) < (31/32) + (2/81) * (-211/32) := by norm_num
theorem acde_denom_pos_2_1_0 : (0:ℝ) < (19/8) + (9/8) * (-13/8) := by norm_num
theorem acde_denom_pos_2_1_1 : (0:ℝ) < (19/8) + (3/4) * (-13/8) := by norm_num
theorem acde_denom_pos_2_1_2 : (0:ℝ) < (13/8) + (1/2) * (-13/8) := by norm_num
theorem acde_denom_pos_2_1_3 : (0:ℝ) < (7/8) + (1/3) * (-13/8) := by norm_num
theorem acde_denom_pos_2_2_0 : (0:ℝ) < (65/16) + (9/8) * (-47/16) := by norm_num
theorem acde_denom_pos_2_2_1 : (0:ℝ) < (65/16) + (3/4) * (-47/16) := by norm_num
theorem acde_denom_pos_2_2_2 : (0:ℝ) < (47/16) + (1/2) * (-47/16) := by norm_num
theorem acde_denom_pos_2_2_3 : (0:ℝ) < (29/16) + (1/3) * (-47/16) := by norm_num
theorem acde_denom_pos_2_2_4 : (0:ℝ) < (15/16) + (2/9) * (-47/16) := by norm_num
theorem acde_denom_pos_2_3_0 : (0:ℝ) < (211/32) + (9/8) * (-157/32) := by norm_num
theorem acde_denom_pos_2_3_1 : (0:ℝ) < (211/32) + (3/4) * (-157/32) := by norm_num
theorem acde_denom_pos_2_3_2 : (0:ℝ) < (157/32) + (1/2) * (-157/32) := by norm_num
theorem acde_denom_pos_2_3_3 : (0:ℝ) < (103/32) + (1/3) * (-157/32) := by norm_num
theorem acde_denom_pos_2_3_4 : (0:ℝ) < (61/32) + (2/9) * (-157/32) := by norm_num
theorem acde_denom_pos_2_3_5 : (0:ℝ) < (31/32) + (4/27) * (-157/32) := by norm_num
theorem acde_denom_pos_3_2_0 : (0:ℝ) < (211/32) + (27/16) * (-103/32) := by norm_num
theorem acde_denom_pos_3_2_1 : (0:ℝ) < (211/32) + (9/8) * (-103/32) := by norm_num
theorem acde_denom_pos_3_2_2 : (0:ℝ) < (157/32) + (3/4) * (-103/32) := by norm_num
theorem acde_denom_pos_3_2_3 : (0:ℝ) < (103/32) + (1/2) * (-103/32) := by norm_num
theorem acde_denom_pos_3_2_4 : (0:ℝ) < (61/32) + (1/3) * (-103/32) := by norm_num
theorem acde_denom_pos_3_2_5 : (0:ℝ) < (31/32) + (2/9) * (-103/32) := by norm_num

theorem gapD1_11_at_two (alpha X : ℝ) :
    (-alpha + 1 / 2) * 2 + (alpha + 1 - 2 * X) = -(alpha - 2) - 2 * X := by ring

theorem gapD1_11_neg_of_alpha_gt (alpha X : ℝ) (hX : 0 ≤ X)
    (h : 2 < alpha) : -(alpha - 2) - 2 * X < 0 := by linarith

end BandJ2Stage2
