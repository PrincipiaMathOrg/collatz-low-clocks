import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage7

/-! Stage9 draft lean-282e40ac071f DO NOT SUBMIT until stage7 landed
and import probe passes: sharp j=2 band bounds. On the G-interval
alpha in [T/2, 3T/2] with concrete t = (2/3)^(m+2), m >= 6, each
j=2 gap satisfies |gap| <= (T/2) * (-A) where A is its (negative)
factor intercept, since the factor A + L*t with L > 0, t >= 0 lies
in [A, 0). EACD bounds are exactly 2 for d = 1, 2, 3. Concrete
CDEA predicate identification NOT in this file. -/
namespace BandJ2Stage9

open BandJ2Stage1 BandJ2Stage7

theorem gapD2_1_band_abs {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (hlo : (8 / 3 : ℝ) / 2 ≤ alpha) (hhi : alpha ≤ 3 * (8 / 3) / 2) :
    |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤ 18 / 13 := by
  have ht0 : (0 : ℝ) ≤ (2 / 3) ^ (m + 2) := le_of_lt (t_pos m)
  have h := band_abs_le_of_factor_neg (T := (8 / 3 : ℝ))
    (f := (-27 / 26) + (9 / 13) * (2 / 3 : ℝ) ^ (m + 2)) (C := 27 / 26)
    (by norm_num) hlo hhi (gapD2_1_eq alpha _)
    (gapD2_1_factor_neg (t_lt_one_of_m_ge_six hm)) (by linarith)
    (by norm_num)
  refine le_trans h (by norm_num)

theorem gapE2_1_band_abs {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (hlo : (8 / 3 : ℝ) / 2 ≤ alpha) (hhi : alpha ≤ 3 * (8 / 3) / 2) :
    |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤ 2 := by
  have ht0 : (0 : ℝ) ≤ (2 / 3) ^ (m + 2) := le_of_lt (t_pos m)
  have h := band_abs_le_of_factor_neg (T := (8 / 3 : ℝ))
    (f := (-3 / 2) + (3 / 2) * (2 / 3 : ℝ) ^ (m + 2)) (C := 3 / 2)
    (by norm_num) hlo hhi (gapE2_1_eq alpha _)
    (gapE2_1_factor_neg (t_lt_one_of_m_ge_six hm)) (by linarith)
    (by norm_num)
  refine le_trans h (by norm_num)

theorem gapD2_2_band_abs {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (hlo : (16 / 9 : ℝ) / 2 ≤ alpha) (hhi : alpha ≤ 3 * (16 / 9) / 2) :
    |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤ 54 / 47 := by
  have ht0 : (0 : ℝ) ≤ (2 / 3) ^ (m + 2) := le_of_lt (t_pos m)
  have h := band_abs_le_of_factor_neg (T := (16 / 9 : ℝ))
    (f := (-243 / 188) + (27 / 47) * (2 / 3 : ℝ) ^ (m + 2))
    (C := 243 / 188)
    (by norm_num) hlo hhi (gapD2_2_eq alpha _)
    (gapD2_2_factor_neg (t_lt_one_of_m_ge_six hm)) (by linarith)
    (by norm_num)
  refine le_trans h (by norm_num)

theorem gapE2_2_band_abs {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (hlo : (16 / 9 : ℝ) / 2 ≤ alpha) (hhi : alpha ≤ 3 * (16 / 9) / 2) :
    |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤ 2 := by
  have ht0 : (0 : ℝ) ≤ (2 / 3) ^ (m + 2) := le_of_lt (t_pos m)
  have h := band_abs_le_of_factor_neg (T := (16 / 9 : ℝ))
    (f := (-9 / 4) + (9 / 4) * (2 / 3 : ℝ) ^ (m + 2)) (C := 9 / 4)
    (by norm_num) hlo hhi (gapE2_2_eq alpha _)
    (gapE2_2_factor_neg (t_lt_one_of_m_ge_six hm)) (by linarith)
    (by norm_num)
  refine le_trans h (by norm_num)

theorem gapD2_3_band_abs {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (hlo : (32 / 27 : ℝ) / 2 ≤ alpha) (hhi : alpha ≤ 3 * (32 / 27) / 2) :
    |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤ 162 / 157 := by
  have ht0 : (0 : ℝ) ≤ (2 / 3) ^ (m + 2) := le_of_lt (t_pos m)
  have h := band_abs_le_of_factor_neg (T := (32 / 27 : ℝ))
    (f := (-2187 / 1256) + (81 / 157) * (2 / 3 : ℝ) ^ (m + 2))
    (C := 2187 / 1256)
    (by norm_num) hlo hhi (gapD2_3_eq alpha _)
    (gapD2_3_factor_neg (t_lt_one_of_m_ge_six hm)) (by linarith)
    (by norm_num)
  refine le_trans h (by norm_num)

theorem gapE2_3_band_abs {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (hlo : (32 / 27 : ℝ) / 2 ≤ alpha) (hhi : alpha ≤ 3 * (32 / 27) / 2) :
    |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤ 2 := by
  have ht0 : (0 : ℝ) ≤ (2 / 3) ^ (m + 2) := le_of_lt (t_pos m)
  have h := band_abs_le_of_factor_neg (T := (32 / 27 : ℝ))
    (f := (-27 / 8) + (27 / 8) * (2 / 3 : ℝ) ^ (m + 2)) (C := 27 / 8)
    (by norm_num) hlo hhi (gapE2_3_eq alpha _)
    (gapE2_3_factor_neg (t_lt_one_of_m_ge_six hm)) (by linarith)
    (by norm_num)
  refine le_trans h (by norm_num)

end BandJ2Stage9
