import Mathlib

/-! Stage5 draft lean-282e40ac071f DO NOT SUBMIT until stage4b verdict: rounded band constants Ctab/Cptab dominate exact G-interval C/Cprime values (256-cell interval bound, alpha in [T/2,3T/2], t in [0,(2/3)^8]) from audit/verify_thinking_k_run51.py. G-interval derivation itself and finite scan/assembly NOT in this file. -/
namespace BandJ2Stage5

theorem band_C_le_tab_1_2 : ((94384837/326203500:ℝ)) ≤ ((2/5:ℝ)) := by norm_num
theorem band_Cp_le_tab_1_2 : ((255887833/1776937500:ℝ)) ≤ ((1/5:ℝ)) := by norm_num
theorem band_A_neg_1_2 : ((-75/26:ℝ)) < (0:ℝ) := by norm_num
theorem band_C_le_tab_1_3 : ((20938122595/59161589613:ℝ)) ≤ ((2/5:ℝ)) := by norm_num
theorem band_Cp_le_tab_1_3 : ((4596035939/63332106093:ℝ)) ≤ ((1/5:ℝ)) := by norm_num
theorem band_A_neg_1_3 : ((-531/188:ℝ)) < (0:ℝ) := by norm_num
theorem band_C_le_tab_1_4 : ((20255439236/61588544535:ℝ)) ≤ ((2/5:ℝ)) := by norm_num
theorem band_Cp_le_tab_1_4 : ((278158025668/9420955482375:ℝ)) ≤ ((1/5:ℝ)) := by norm_num
theorem band_A_neg_1_4 : ((-3915/1256:ℝ)) < (0:ℝ) := by norm_num
theorem band_C_le_tab_2_1 : ((0/1:ℝ)) ≤ ((0/1:ℝ)) := by norm_num
theorem band_Cp_le_tab_2_1 : ((0/1:ℝ)) ≤ ((0/1:ℝ)) := by norm_num
theorem band_A_neg_2_1 : ((-27/26:ℝ)) < (0:ℝ) := by norm_num
theorem band_C_le_tab_2_2 : ((0/1:ℝ)) ≤ ((0/1:ℝ)) := by norm_num
theorem band_Cp_le_tab_2_2 : ((0/1:ℝ)) ≤ ((0/1:ℝ)) := by norm_num
theorem band_A_neg_2_2 : ((-243/188:ℝ)) < (0:ℝ) := by norm_num
theorem band_C_le_tab_2_3 : ((0/1:ℝ)) ≤ ((0/1:ℝ)) := by norm_num
theorem band_Cp_le_tab_2_3 : ((0/1:ℝ)) ≤ ((0/1:ℝ)) := by norm_num
theorem band_A_neg_2_3 : ((-2187/1256:ℝ)) < (0:ℝ) := by norm_num
theorem band_C_le_tab_3_2 : ((1808460293732/191422085841:ℝ)) ≤ ((10/1:ℝ)) := by norm_num
theorem band_Cp_le_tab_3_2 : ((54848390756/233807907537:ℝ)) ≤ ((1/4:ℝ)) := by norm_num
theorem band_A_neg_3_2 : ((-549/1256:ℝ)) < (0:ℝ) := by norm_num
end BandJ2Stage5
