import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage8
import Collatz.Community.Ledger.BandJ2Stage26

/-! Stage28 lean-282e40ac071f DO NOT SUBMIT until stage26 verdict:
unit-margin sign bounds for the six j=2 gaps. For m >= 6, if
alpha >= T+1 then gap <= -c, and if alpha <= T-1 then c <= gap,
with c the stage26 lower constants (sign from stage8, magnitude
from stage26). Concrete CDEA predicate identification and
redundancy gap_other assembly NOT in this file;
persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage28

open BandJ2Stage1 BandJ2Stage8 BandJ2Stage26

theorem gapD2_1_le_neg_c_of_alpha_ge {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : (8/3 : ℝ) + 1 ≤ alpha) :
    gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ -(19171/18954 : ℝ) := by
  have hsign : gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 :=
    (gapD2_1_sign_concrete alpha hm).1.2 (by linarith)
  have hmag := gapD2_1_abs_ge_concrete (alpha := alpha) hm
  have habs : (1 : ℝ) ≤ |alpha - (8/3 : ℝ)| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hc : (0 : ℝ) < (19171/18954 : ℝ) := by norm_num
  have hle : (19171/18954 : ℝ) ≤ |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    le_trans (by nlinarith [hmag, habs, hc]) hmag
  rw [abs_of_neg hsign] at hle
  linarith

theorem gapD2_1_ge_c_of_alpha_le {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : alpha ≤ (8/3 : ℝ) - 1) :
    (19171/18954 : ℝ) ≤ gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) := by
  have hsign : 0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) :=
    (gapD2_1_sign_concrete alpha hm).2.2.2 (by linarith)
  have hmag := gapD2_1_abs_ge_concrete (alpha := alpha) hm
  have habs : (1 : ℝ) ≤ |alpha - (8/3 : ℝ)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have hc : (0 : ℝ) < (19171/18954 : ℝ) := by norm_num
  have hle : (19171/18954 : ℝ) ≤ |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    le_trans (by nlinarith [hmag, habs, hc]) hmag
  rw [abs_of_pos hsign] at hle
  exact hle

theorem gapE2_1_le_neg_c_of_alpha_ge {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : (8/3 : ℝ) + 1 ≤ alpha) :
    gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ -(6305/4374 : ℝ) := by
  have hsign : gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 :=
    (gapE2_1_sign_concrete alpha hm).1.2 (by linarith)
  have hmag := gapE2_1_abs_ge_concrete (alpha := alpha) hm
  have habs : (1 : ℝ) ≤ |alpha - (8/3 : ℝ)| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hc : (0 : ℝ) < (6305/4374 : ℝ) := by norm_num
  have hle : (6305/4374 : ℝ) ≤ |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    le_trans (by nlinarith [hmag, habs, hc]) hmag
  rw [abs_of_neg hsign] at hle
  linarith

theorem gapE2_1_ge_c_of_alpha_le {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : alpha ≤ (8/3 : ℝ) - 1) :
    (6305/4374 : ℝ) ≤ gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) := by
  have hsign : 0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) :=
    (gapE2_1_sign_concrete alpha hm).2.2.2 (by linarith)
  have hmag := gapE2_1_abs_ge_concrete (alpha := alpha) hm
  have habs : (1 : ℝ) ≤ |alpha - (8/3 : ℝ)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have hc : (0 : ℝ) < (6305/4374 : ℝ) := by norm_num
  have hle : (6305/4374 : ℝ) ≤ |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    le_trans (by nlinarith [hmag, habs, hc]) hmag
  rw [abs_of_pos hsign] at hle
  exact hle

theorem gapD2_2_le_neg_c_of_alpha_ge {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : (16/9 : ℝ) + 1 ≤ alpha) :
    gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ -(58025/45684 : ℝ) := by
  have hsign : gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 :=
    (gapD2_2_sign_concrete alpha hm).1.2 (by linarith)
  have hmag := gapD2_2_abs_ge_concrete (alpha := alpha) hm
  have habs : (1 : ℝ) ≤ |alpha - (16/9 : ℝ)| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hc : (0 : ℝ) < (58025/45684 : ℝ) := by norm_num
  have hle : (58025/45684 : ℝ) ≤ |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    le_trans (by nlinarith [hmag, habs, hc]) hmag
  rw [abs_of_neg hsign] at hle
  linarith

theorem gapD2_2_ge_c_of_alpha_le {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : alpha ≤ (16/9 : ℝ) - 1) :
    (58025/45684 : ℝ) ≤ gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) := by
  have hsign : 0 < gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) :=
    (gapD2_2_sign_concrete alpha hm).2.2.2 (by linarith)
  have hmag := gapD2_2_abs_ge_concrete (alpha := alpha) hm
  have habs : (1 : ℝ) ≤ |alpha - (16/9 : ℝ)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have hc : (0 : ℝ) < (58025/45684 : ℝ) := by norm_num
  have hle : (58025/45684 : ℝ) ≤ |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    le_trans (by nlinarith [hmag, habs, hc]) hmag
  rw [abs_of_pos hsign] at hle
  exact hle

theorem gapE2_2_le_neg_c_of_alpha_ge {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : (16/9 : ℝ) + 1 ≤ alpha) :
    gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ -(6305/2916 : ℝ) := by
  have hsign : gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 :=
    (gapE2_2_sign_concrete alpha hm).1.2 (by linarith)
  have hmag := gapE2_2_abs_ge_concrete (alpha := alpha) hm
  have habs : (1 : ℝ) ≤ |alpha - (16/9 : ℝ)| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hc : (0 : ℝ) < (6305/2916 : ℝ) := by norm_num
  have hle : (6305/2916 : ℝ) ≤ |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    le_trans (by nlinarith [hmag, habs, hc]) hmag
  rw [abs_of_neg hsign] at hle
  linarith

theorem gapE2_2_ge_c_of_alpha_le {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : alpha ≤ (16/9 : ℝ) - 1) :
    (6305/2916 : ℝ) ≤ gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) := by
  have hsign : 0 < gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) :=
    (gapE2_2_sign_concrete alpha hm).2.2.2 (by linarith)
  have hmag := gapE2_2_abs_ge_concrete (alpha := alpha) hm
  have habs : (1 : ℝ) ≤ |alpha - (16/9 : ℝ)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have hc : (0 : ℝ) < (6305/2916 : ℝ) := by norm_num
  have hle : (6305/2916 : ℝ) ≤ |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    le_trans (by nlinarith [hmag, habs, hc]) hmag
  rw [abs_of_pos hsign] at hle
  exact hle

theorem gapD2_3_le_neg_c_of_alpha_ge {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : (32/27 : ℝ) + 1 ≤ alpha) :
    gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ -(175099/101736 : ℝ) := by
  have hsign : gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 :=
    (gapD2_3_sign_concrete alpha hm).1.2 (by linarith)
  have hmag := gapD2_3_abs_ge_concrete (alpha := alpha) hm
  have habs : (1 : ℝ) ≤ |alpha - (32/27 : ℝ)| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hc : (0 : ℝ) < (175099/101736 : ℝ) := by norm_num
  have hle : (175099/101736 : ℝ) ≤ |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    le_trans (by nlinarith [hmag, habs, hc]) hmag
  rw [abs_of_neg hsign] at hle
  linarith

theorem gapD2_3_ge_c_of_alpha_le {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : alpha ≤ (32/27 : ℝ) - 1) :
    (175099/101736 : ℝ) ≤ gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) := by
  have hsign : 0 < gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) :=
    (gapD2_3_sign_concrete alpha hm).2.2.2 (by linarith)
  have hmag := gapD2_3_abs_ge_concrete (alpha := alpha) hm
  have habs : (1 : ℝ) ≤ |alpha - (32/27 : ℝ)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have hc : (0 : ℝ) < (175099/101736 : ℝ) := by norm_num
  have hle : (175099/101736 : ℝ) ≤ |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    le_trans (by nlinarith [hmag, habs, hc]) hmag
  rw [abs_of_pos hsign] at hle
  exact hle

theorem gapE2_3_le_neg_c_of_alpha_ge {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : (32/27 : ℝ) + 1 ≤ alpha) :
    gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ -(6305/1944 : ℝ) := by
  have hsign : gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 :=
    (gapE2_3_sign_concrete alpha hm).1.2 (by linarith)
  have hmag := gapE2_3_abs_ge_concrete (alpha := alpha) hm
  have habs : (1 : ℝ) ≤ |alpha - (32/27 : ℝ)| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hc : (0 : ℝ) < (6305/1944 : ℝ) := by norm_num
  have hle : (6305/1944 : ℝ) ≤ |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    le_trans (by nlinarith [hmag, habs, hc]) hmag
  rw [abs_of_neg hsign] at hle
  linarith

theorem gapE2_3_ge_c_of_alpha_le {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : alpha ≤ (32/27 : ℝ) - 1) :
    (6305/1944 : ℝ) ≤ gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) := by
  have hsign : 0 < gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) :=
    (gapE2_3_sign_concrete alpha hm).2.2.2 (by linarith)
  have hmag := gapE2_3_abs_ge_concrete (alpha := alpha) hm
  have habs : (1 : ℝ) ≤ |alpha - (32/27 : ℝ)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have hc : (0 : ℝ) < (6305/1944 : ℝ) := by norm_num
  have hle : (6305/1944 : ℝ) ≤ |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
    le_trans (by nlinarith [hmag, habs, hc]) hmag
  rw [abs_of_pos hsign] at hle
  exact hle

end BandJ2Stage28
