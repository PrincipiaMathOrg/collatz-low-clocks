import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage7
import Collatz.Community.Ledger.BandJ2Stage25

/-! Stage26 lean-282e40ac071f DO NOT SUBMIT until stage25 verdict:
concrete-t lower bounds for the six j=2 gaps. For m >= 6,
t = (2/3)^(m+2) <= (2/3)^8 = 256/6561 (stage7), so each negative
factor is bounded away from zero: |f| >= c with
c = 19171/18954, 6305/4374, 58025/45684, 6305/2916,
175099/101736, 6305/1944 (d=1,2,3 DEAC/EACD), hence
c*|alpha-T| <= |gap| (complementing the stage25 upper bounds).
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage26

open BandJ2Stage1 BandJ2Stage7

theorem gapD2_1_factor_abs_ge_concrete {m : ℕ} (hm : 6 ≤ m) :
    (19171/18954 : ℝ) ≤ |((-27/26) + (9/13) * ((2 / 3 : ℝ) ^ (m + 2)))| := by
  have ht : (2 / 3 : ℝ) ^ (m + 2) ≤ 256 / 6561 :=
    le_trans (t_le_of_m_ge_six hm) (by norm_num)
  have ht1 := t_lt_one_of_m_ge_six hm
  have hf := gapD2_1_factor_neg ht1
  rw [abs_of_neg hf]
  linarith

theorem gapD2_1_abs_ge_concrete {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (19171/18954 : ℝ) * |alpha - (8/3 : ℝ)| ≤
      |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  rw [gapD2_1_eq, abs_mul]
  have h := gapD2_1_factor_abs_ge_concrete hm
  calc (19171/18954 : ℝ) * |alpha - (8/3 : ℝ)|
      ≤ |((-27/26) + (9/13) * ((2 / 3 : ℝ) ^ (m + 2)))| * |alpha - (8/3 : ℝ)| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = |alpha - (8/3 : ℝ)| *
        |((-27/26) + (9/13) * ((2 / 3 : ℝ) ^ (m + 2)))| := by ring

theorem gapE2_1_factor_abs_ge_concrete {m : ℕ} (hm : 6 ≤ m) :
    (6305/4374 : ℝ) ≤ |((-3/2) + (3/2) * ((2 / 3 : ℝ) ^ (m + 2)))| := by
  have ht : (2 / 3 : ℝ) ^ (m + 2) ≤ 256 / 6561 :=
    le_trans (t_le_of_m_ge_six hm) (by norm_num)
  have ht1 := t_lt_one_of_m_ge_six hm
  have hf := gapE2_1_factor_neg ht1
  rw [abs_of_neg hf]
  linarith

theorem gapE2_1_abs_ge_concrete {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (6305/4374 : ℝ) * |alpha - (8/3 : ℝ)| ≤
      |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  rw [gapE2_1_eq, abs_mul]
  have h := gapE2_1_factor_abs_ge_concrete hm
  calc (6305/4374 : ℝ) * |alpha - (8/3 : ℝ)|
      ≤ |((-3/2) + (3/2) * ((2 / 3 : ℝ) ^ (m + 2)))| * |alpha - (8/3 : ℝ)| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = |alpha - (8/3 : ℝ)| *
        |((-3/2) + (3/2) * ((2 / 3 : ℝ) ^ (m + 2)))| := by ring

theorem gapD2_2_factor_abs_ge_concrete {m : ℕ} (hm : 6 ≤ m) :
    (58025/45684 : ℝ) ≤ |((-243/188) + (27/47) * ((2 / 3 : ℝ) ^ (m + 2)))| := by
  have ht : (2 / 3 : ℝ) ^ (m + 2) ≤ 256 / 6561 :=
    le_trans (t_le_of_m_ge_six hm) (by norm_num)
  have ht1 := t_lt_one_of_m_ge_six hm
  have hf := gapD2_2_factor_neg ht1
  rw [abs_of_neg hf]
  linarith

theorem gapD2_2_abs_ge_concrete {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (58025/45684 : ℝ) * |alpha - (16/9 : ℝ)| ≤
      |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  rw [gapD2_2_eq, abs_mul]
  have h := gapD2_2_factor_abs_ge_concrete hm
  calc (58025/45684 : ℝ) * |alpha - (16/9 : ℝ)|
      ≤ |((-243/188) + (27/47) * ((2 / 3 : ℝ) ^ (m + 2)))| * |alpha - (16/9 : ℝ)| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = |alpha - (16/9 : ℝ)| *
        |((-243/188) + (27/47) * ((2 / 3 : ℝ) ^ (m + 2)))| := by ring

theorem gapE2_2_factor_abs_ge_concrete {m : ℕ} (hm : 6 ≤ m) :
    (6305/2916 : ℝ) ≤ |((-9/4) + (9/4) * ((2 / 3 : ℝ) ^ (m + 2)))| := by
  have ht : (2 / 3 : ℝ) ^ (m + 2) ≤ 256 / 6561 :=
    le_trans (t_le_of_m_ge_six hm) (by norm_num)
  have ht1 := t_lt_one_of_m_ge_six hm
  have hf := gapE2_2_factor_neg ht1
  rw [abs_of_neg hf]
  linarith

theorem gapE2_2_abs_ge_concrete {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (6305/2916 : ℝ) * |alpha - (16/9 : ℝ)| ≤
      |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  rw [gapE2_2_eq, abs_mul]
  have h := gapE2_2_factor_abs_ge_concrete hm
  calc (6305/2916 : ℝ) * |alpha - (16/9 : ℝ)|
      ≤ |((-9/4) + (9/4) * ((2 / 3 : ℝ) ^ (m + 2)))| * |alpha - (16/9 : ℝ)| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = |alpha - (16/9 : ℝ)| *
        |((-9/4) + (9/4) * ((2 / 3 : ℝ) ^ (m + 2)))| := by ring

theorem gapD2_3_factor_abs_ge_concrete {m : ℕ} (hm : 6 ≤ m) :
    (175099/101736 : ℝ) ≤ |((-2187/1256) + (81/157) * ((2 / 3 : ℝ) ^ (m + 2)))| := by
  have ht : (2 / 3 : ℝ) ^ (m + 2) ≤ 256 / 6561 :=
    le_trans (t_le_of_m_ge_six hm) (by norm_num)
  have ht1 := t_lt_one_of_m_ge_six hm
  have hf := gapD2_3_factor_neg ht1
  rw [abs_of_neg hf]
  linarith

theorem gapD2_3_abs_ge_concrete {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (175099/101736 : ℝ) * |alpha - (32/27 : ℝ)| ≤
      |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  rw [gapD2_3_eq, abs_mul]
  have h := gapD2_3_factor_abs_ge_concrete hm
  calc (175099/101736 : ℝ) * |alpha - (32/27 : ℝ)|
      ≤ |((-2187/1256) + (81/157) * ((2 / 3 : ℝ) ^ (m + 2)))| * |alpha - (32/27 : ℝ)| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = |alpha - (32/27 : ℝ)| *
        |((-2187/1256) + (81/157) * ((2 / 3 : ℝ) ^ (m + 2)))| := by ring

theorem gapE2_3_factor_abs_ge_concrete {m : ℕ} (hm : 6 ≤ m) :
    (6305/1944 : ℝ) ≤ |((-27/8) + (27/8) * ((2 / 3 : ℝ) ^ (m + 2)))| := by
  have ht : (2 / 3 : ℝ) ^ (m + 2) ≤ 256 / 6561 :=
    le_trans (t_le_of_m_ge_six hm) (by norm_num)
  have ht1 := t_lt_one_of_m_ge_six hm
  have hf := gapE2_3_factor_neg ht1
  rw [abs_of_neg hf]
  linarith

theorem gapE2_3_abs_ge_concrete {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (6305/1944 : ℝ) * |alpha - (32/27 : ℝ)| ≤
      |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  rw [gapE2_3_eq, abs_mul]
  have h := gapE2_3_factor_abs_ge_concrete hm
  calc (6305/1944 : ℝ) * |alpha - (32/27 : ℝ)|
      ≤ |((-27/8) + (27/8) * ((2 / 3 : ℝ) ^ (m + 2)))| * |alpha - (32/27 : ℝ)| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = |alpha - (32/27 : ℝ)| *
        |((-27/8) + (27/8) * ((2 / 3 : ℝ) ^ (m + 2)))| := by ring

end BandJ2Stage26
