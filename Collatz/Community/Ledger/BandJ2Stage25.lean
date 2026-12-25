import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage24

/-! Stage25 lean-282e40ac071f DO NOT SUBMIT until stage24 verdict:
explicit factor bounds and Lipschitz estimates for the six j=2
gaps. For 0 <= t < 1 each negative factor has |f| <= C with
C = 27/26, 3/2, 243/188, 9/4, 2187/1256, 27/8 (d=1,2,3 DEAC/EACD),
hence |gap| <= C*|alpha-T| and |gap(alpha2)-gap(alpha1)| <=
C*|alpha2-alpha1|. Concrete CDEA predicate identification and
redundancy gap_other assembly NOT in this file;
persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage25

open BandJ2Stage1 BandJ2Stage24

theorem gapD2_1_factor_abs_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |((-27/26) + (9/13) * t)| ≤ (27/26 : ℝ) := by
  have hf := gapD2_1_factor_neg ht1
  rw [abs_of_neg hf]
  linarith

theorem gapD2_1_abs_le {alpha t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |gapD2_1 alpha t| ≤ (27/26 : ℝ) * |alpha - (8/3 : ℝ)| := by
  rw [gapD2_1_eq, abs_mul]
  have h := gapD2_1_factor_abs_le ht0 ht1
  calc |alpha - (8/3 : ℝ)| * |((-27/26) + (9/13) * t)|
      ≤ |alpha - (8/3 : ℝ)| * (27/26 : ℝ) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (27/26 : ℝ) * |alpha - (8/3 : ℝ)| := by ring

theorem gapD2_1_lipschitz {alpha1 alpha2 t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    |gapD2_1 alpha2 t - gapD2_1 alpha1 t| ≤
      (27/26 : ℝ) * |alpha2 - alpha1| := by
  rw [gapD2_1_sub, abs_mul]
  have h := gapD2_1_factor_abs_le ht0 ht1
  calc |alpha2 - alpha1| * |((-27/26) + (9/13) * t)|
      ≤ |alpha2 - alpha1| * (27/26 : ℝ) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (27/26 : ℝ) * |alpha2 - alpha1| := by ring

theorem gapE2_1_factor_abs_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |((-3/2) + (3/2) * t)| ≤ (3/2 : ℝ) := by
  have hf := gapE2_1_factor_neg ht1
  rw [abs_of_neg hf]
  linarith

theorem gapE2_1_abs_le {alpha t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |gapE2_1 alpha t| ≤ (3/2 : ℝ) * |alpha - (8/3 : ℝ)| := by
  rw [gapE2_1_eq, abs_mul]
  have h := gapE2_1_factor_abs_le ht0 ht1
  calc |alpha - (8/3 : ℝ)| * |((-3/2) + (3/2) * t)|
      ≤ |alpha - (8/3 : ℝ)| * (3/2 : ℝ) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (3/2 : ℝ) * |alpha - (8/3 : ℝ)| := by ring

theorem gapE2_1_lipschitz {alpha1 alpha2 t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    |gapE2_1 alpha2 t - gapE2_1 alpha1 t| ≤
      (3/2 : ℝ) * |alpha2 - alpha1| := by
  rw [gapE2_1_sub, abs_mul]
  have h := gapE2_1_factor_abs_le ht0 ht1
  calc |alpha2 - alpha1| * |((-3/2) + (3/2) * t)|
      ≤ |alpha2 - alpha1| * (3/2 : ℝ) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (3/2 : ℝ) * |alpha2 - alpha1| := by ring

theorem gapD2_2_factor_abs_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |((-243/188) + (27/47) * t)| ≤ (243/188 : ℝ) := by
  have hf := gapD2_2_factor_neg ht1
  rw [abs_of_neg hf]
  linarith

theorem gapD2_2_abs_le {alpha t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |gapD2_2 alpha t| ≤ (243/188 : ℝ) * |alpha - (16/9 : ℝ)| := by
  rw [gapD2_2_eq, abs_mul]
  have h := gapD2_2_factor_abs_le ht0 ht1
  calc |alpha - (16/9 : ℝ)| * |((-243/188) + (27/47) * t)|
      ≤ |alpha - (16/9 : ℝ)| * (243/188 : ℝ) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (243/188 : ℝ) * |alpha - (16/9 : ℝ)| := by ring

theorem gapD2_2_lipschitz {alpha1 alpha2 t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    |gapD2_2 alpha2 t - gapD2_2 alpha1 t| ≤
      (243/188 : ℝ) * |alpha2 - alpha1| := by
  rw [gapD2_2_sub, abs_mul]
  have h := gapD2_2_factor_abs_le ht0 ht1
  calc |alpha2 - alpha1| * |((-243/188) + (27/47) * t)|
      ≤ |alpha2 - alpha1| * (243/188 : ℝ) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (243/188 : ℝ) * |alpha2 - alpha1| := by ring

theorem gapE2_2_factor_abs_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |((-9/4) + (9/4) * t)| ≤ (9/4 : ℝ) := by
  have hf := gapE2_2_factor_neg ht1
  rw [abs_of_neg hf]
  linarith

theorem gapE2_2_abs_le {alpha t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |gapE2_2 alpha t| ≤ (9/4 : ℝ) * |alpha - (16/9 : ℝ)| := by
  rw [gapE2_2_eq, abs_mul]
  have h := gapE2_2_factor_abs_le ht0 ht1
  calc |alpha - (16/9 : ℝ)| * |((-9/4) + (9/4) * t)|
      ≤ |alpha - (16/9 : ℝ)| * (9/4 : ℝ) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (9/4 : ℝ) * |alpha - (16/9 : ℝ)| := by ring

theorem gapE2_2_lipschitz {alpha1 alpha2 t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    |gapE2_2 alpha2 t - gapE2_2 alpha1 t| ≤
      (9/4 : ℝ) * |alpha2 - alpha1| := by
  rw [gapE2_2_sub, abs_mul]
  have h := gapE2_2_factor_abs_le ht0 ht1
  calc |alpha2 - alpha1| * |((-9/4) + (9/4) * t)|
      ≤ |alpha2 - alpha1| * (9/4 : ℝ) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (9/4 : ℝ) * |alpha2 - alpha1| := by ring

theorem gapD2_3_factor_abs_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |((-2187/1256) + (81/157) * t)| ≤ (2187/1256 : ℝ) := by
  have hf := gapD2_3_factor_neg ht1
  rw [abs_of_neg hf]
  linarith

theorem gapD2_3_abs_le {alpha t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |gapD2_3 alpha t| ≤ (2187/1256 : ℝ) * |alpha - (32/27 : ℝ)| := by
  rw [gapD2_3_eq, abs_mul]
  have h := gapD2_3_factor_abs_le ht0 ht1
  calc |alpha - (32/27 : ℝ)| * |((-2187/1256) + (81/157) * t)|
      ≤ |alpha - (32/27 : ℝ)| * (2187/1256 : ℝ) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (2187/1256 : ℝ) * |alpha - (32/27 : ℝ)| := by ring

theorem gapD2_3_lipschitz {alpha1 alpha2 t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    |gapD2_3 alpha2 t - gapD2_3 alpha1 t| ≤
      (2187/1256 : ℝ) * |alpha2 - alpha1| := by
  rw [gapD2_3_sub, abs_mul]
  have h := gapD2_3_factor_abs_le ht0 ht1
  calc |alpha2 - alpha1| * |((-2187/1256) + (81/157) * t)|
      ≤ |alpha2 - alpha1| * (2187/1256 : ℝ) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (2187/1256 : ℝ) * |alpha2 - alpha1| := by ring

theorem gapE2_3_factor_abs_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |((-27/8) + (27/8) * t)| ≤ (27/8 : ℝ) := by
  have hf := gapE2_3_factor_neg ht1
  rw [abs_of_neg hf]
  linarith

theorem gapE2_3_abs_le {alpha t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |gapE2_3 alpha t| ≤ (27/8 : ℝ) * |alpha - (32/27 : ℝ)| := by
  rw [gapE2_3_eq, abs_mul]
  have h := gapE2_3_factor_abs_le ht0 ht1
  calc |alpha - (32/27 : ℝ)| * |((-27/8) + (27/8) * t)|
      ≤ |alpha - (32/27 : ℝ)| * (27/8 : ℝ) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (27/8 : ℝ) * |alpha - (32/27 : ℝ)| := by ring

theorem gapE2_3_lipschitz {alpha1 alpha2 t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    |gapE2_3 alpha2 t - gapE2_3 alpha1 t| ≤
      (27/8 : ℝ) * |alpha2 - alpha1| := by
  rw [gapE2_3_sub, abs_mul]
  have h := gapE2_3_factor_abs_le ht0 ht1
  calc |alpha2 - alpha1| * |((-27/8) + (27/8) * t)|
      ≤ |alpha2 - alpha1| * (27/8 : ℝ) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (27/8 : ℝ) * |alpha2 - alpha1| := by ring

end BandJ2Stage25
