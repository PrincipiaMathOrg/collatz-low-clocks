import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage7
import Collatz.Community.Ledger.BandJ2Stage25
import Collatz.Community.Ledger.BandJ2Stage26

/-! Stage33 lean-282e40ac071f DO NOT SUBMIT until stage32 verdict:
sharp ratio form of DEAC/EACD domination at concrete
t = (2/3)^(m+2), m >= 6. Per d = 1,2,3, stage25 upper C_D and
stage26 lower c_E give |gapD2_d| <= (C_D/c_E) * |gapE2_d| with
C_D/c_E = 59049/81965, 177147/296335, 531441/989885 (all < 1,
sharper than stage29). Concrete CDEA predicate identification
and redundancy gap_other assembly NOT in this file;
persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage33

open BandJ2Stage1 BandJ2Stage7 BandJ2Stage25 BandJ2Stage26

theorem gapD2_1_abs_le_ratio_gapE2_1 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (59049/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have hup := gapD2_1_abs_le (alpha := alpha)
    (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)
  have hlow := gapE2_1_abs_ge_concrete (alpha := alpha) hm
  have h1 : (59049/81965 : ℝ) * ((6305/4374 : ℝ) * |alpha - (8/3 : ℝ)|) ≤
      (59049/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    mul_le_mul_of_nonneg_left hlow (by norm_num)
  have h2 : (59049/81965 : ℝ) * ((6305/4374 : ℝ) * |alpha - (8/3 : ℝ)|) =
      (27/26 : ℝ) * |alpha - (8/3 : ℝ)| := by ring
  exact le_trans hup (h2 ▸ h1)

theorem gapD2_2_abs_le_ratio_gapE2_2 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (177147/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have hup := gapD2_2_abs_le (alpha := alpha)
    (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)
  have hlow := gapE2_2_abs_ge_concrete (alpha := alpha) hm
  have h1 : (177147/296335 : ℝ) * ((6305/2916 : ℝ) * |alpha - (16/9 : ℝ)|) ≤
      (177147/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    mul_le_mul_of_nonneg_left hlow (by norm_num)
  have h2 : (177147/296335 : ℝ) * ((6305/2916 : ℝ) * |alpha - (16/9 : ℝ)|) =
      (243/188 : ℝ) * |alpha - (16/9 : ℝ)| := by ring
  exact le_trans hup (h2 ▸ h1)

theorem gapD2_3_abs_le_ratio_gapE2_3 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (531441/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have hup := gapD2_3_abs_le (alpha := alpha)
    (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)
  have hlow := gapE2_3_abs_ge_concrete (alpha := alpha) hm
  have h1 : (531441/989885 : ℝ) * ((6305/1944 : ℝ) * |alpha - (32/27 : ℝ)|) ≤
      (531441/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    mul_le_mul_of_nonneg_left hlow (by norm_num)
  have h2 : (531441/989885 : ℝ) * ((6305/1944 : ℝ) * |alpha - (32/27 : ℝ)|) =
      (2187/1256 : ℝ) * |alpha - (32/27 : ℝ)| := by ring
  exact le_trans hup (h2 ▸ h1)

end BandJ2Stage33
