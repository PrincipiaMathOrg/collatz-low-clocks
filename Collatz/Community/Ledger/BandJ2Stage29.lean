import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage7
import Collatz.Community.Ledger.BandJ2Stage25
import Collatz.Community.Ledger.BandJ2Stage26

/-! Stage29 lean-282e40ac071f DO NOT SUBMIT until stage28 verdict:
DEAC/EACD gap domination at concrete t = (2/3)^(m+2), m >= 6.
Per d = 1,2,3 the stage25 upper constant for the DEAC gap
(C = 27/26, 243/188, 2187/1256) is strictly below the stage26
lower constant for the EACD gap (c = 6305/4374, 6305/2916,
6305/1944), hence |gapD2_d| <= |gapE2_d| for every alpha, with
strict inequality when alpha differs from the threshold
T = 8/3, 16/9, 32/27. Concrete CDEA predicate identification
and redundancy gap_other assembly NOT in this file;
persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage29

open BandJ2Stage1 BandJ2Stage7 BandJ2Stage25 BandJ2Stage26

theorem gapD2_1_abs_le_gapE2_1 {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have hup := gapD2_1_abs_le (alpha := alpha)
    (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)
  have hlow := gapE2_1_abs_ge_concrete (alpha := alpha) hm
  have hmid : (27/26 : ℝ) * |alpha - (8/3 : ℝ)| ≤
      (6305/4374 : ℝ) * |alpha - (8/3 : ℝ)| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  exact le_trans hup (le_trans hmid hlow)

theorem gapD2_1_abs_lt_gapE2_1 {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (ha : alpha ≠ (8/3 : ℝ)) :
    |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| <
      |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have hup := gapD2_1_abs_le (alpha := alpha)
    (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)
  have hlow := gapE2_1_abs_ge_concrete (alpha := alpha) hm
  have hpos : (0 : ℝ) < |alpha - (8/3 : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr ha)
  have hmid : (27/26 : ℝ) * |alpha - (8/3 : ℝ)| <
      (6305/4374 : ℝ) * |alpha - (8/3 : ℝ)| :=
    mul_lt_mul_of_pos_right (by norm_num) hpos
  exact lt_of_le_of_lt hup (lt_of_lt_of_le hmid hlow)

theorem gapD2_2_abs_le_gapE2_2 {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have hup := gapD2_2_abs_le (alpha := alpha)
    (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)
  have hlow := gapE2_2_abs_ge_concrete (alpha := alpha) hm
  have hmid : (243/188 : ℝ) * |alpha - (16/9 : ℝ)| ≤
      (6305/2916 : ℝ) * |alpha - (16/9 : ℝ)| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  exact le_trans hup (le_trans hmid hlow)

theorem gapD2_2_abs_lt_gapE2_2 {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (ha : alpha ≠ (16/9 : ℝ)) :
    |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| <
      |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have hup := gapD2_2_abs_le (alpha := alpha)
    (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)
  have hlow := gapE2_2_abs_ge_concrete (alpha := alpha) hm
  have hpos : (0 : ℝ) < |alpha - (16/9 : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr ha)
  have hmid : (243/188 : ℝ) * |alpha - (16/9 : ℝ)| <
      (6305/2916 : ℝ) * |alpha - (16/9 : ℝ)| :=
    mul_lt_mul_of_pos_right (by norm_num) hpos
  exact lt_of_le_of_lt hup (lt_of_lt_of_le hmid hlow)

theorem gapD2_3_abs_le_gapE2_3 {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have hup := gapD2_3_abs_le (alpha := alpha)
    (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)
  have hlow := gapE2_3_abs_ge_concrete (alpha := alpha) hm
  have hmid : (2187/1256 : ℝ) * |alpha - (32/27 : ℝ)| ≤
      (6305/1944 : ℝ) * |alpha - (32/27 : ℝ)| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  exact le_trans hup (le_trans hmid hlow)

theorem gapD2_3_abs_lt_gapE2_3 {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (ha : alpha ≠ (32/27 : ℝ)) :
    |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| <
      |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have hup := gapD2_3_abs_le (alpha := alpha)
    (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)
  have hlow := gapE2_3_abs_ge_concrete (alpha := alpha) hm
  have hpos : (0 : ℝ) < |alpha - (32/27 : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr ha)
  have hmid : (2187/1256 : ℝ) * |alpha - (32/27 : ℝ)| <
      (6305/1944 : ℝ) * |alpha - (32/27 : ℝ)| :=
    mul_lt_mul_of_pos_right (by norm_num) hpos
  exact lt_of_le_of_lt hup (lt_of_lt_of_le hmid hlow)

end BandJ2Stage29
