import Mathlib
import Collatz.Community.Ledger.BandJ2Stage8

/-! Stage13 draft lean-282e40ac071f DO NOT SUBMIT until stage12 verdict:
intermediate mixed-sign bands completing the j=2 sign table. For
m >= 6, t = (2/3)^(m+2): alpha in (16/9, 8/3) gives d=1 gaps
positive and d=2,3 gaps negative; alpha in (32/27, 16/9) gives
d=1,2 gaps positive and d=3 gaps negative; alpha = 16/9 gives
d=2 gaps zero with d=1 positive, d=3 negative; alpha = 32/27
gives d=3 gaps zero with d=1,2 positive. Concrete CDEA predicate
identification NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage13

open BandJ2Stage1 BandJ2Stage8

theorem mixed_band_mid {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (hlo : (16 / 9 : ℝ) < alpha) (hhi : alpha < (8 / 3 : ℝ)) :
    0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 :=
  ⟨(gapD2_1_sign_concrete alpha hm).2.2.mpr hhi,
    (gapE2_1_sign_concrete alpha hm).2.2.mpr hhi,
    (gapD2_2_sign_concrete alpha hm).1.mpr hlo,
    (gapE2_2_sign_concrete alpha hm).1.mpr hlo,
    (gapD2_3_sign_concrete alpha hm).1.mpr (by linarith),
    (gapE2_3_sign_concrete alpha hm).1.mpr (by linarith)⟩

theorem mixed_band_low {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (hlo : (32 / 27 : ℝ) < alpha) (hhi : alpha < (16 / 9 : ℝ)) :
    0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 :=
  ⟨(gapD2_1_sign_concrete alpha hm).2.2.mpr (by linarith),
    (gapE2_1_sign_concrete alpha hm).2.2.mpr (by linarith),
    (gapD2_2_sign_concrete alpha hm).2.2.mpr hhi,
    (gapE2_2_sign_concrete alpha hm).2.2.mpr hhi,
    (gapD2_3_sign_concrete alpha hm).1.mpr hlo,
    (gapE2_3_sign_concrete alpha hm).1.mpr hlo⟩

theorem mixed_band_eq_mid {m : ℕ} (hm : 6 ≤ m) :
    0 < gapD2_1 (16 / 9 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 (16 / 9 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_2 (16 / 9 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapE2_2 (16 / 9 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapD2_3 (16 / 9 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 (16 / 9 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) < 0 :=
  ⟨(gapD2_1_sign_concrete _ hm).2.2.mpr (by norm_num),
    (gapE2_1_sign_concrete _ hm).2.2.mpr (by norm_num),
    (gapD2_2_sign_concrete _ hm).2.1.mpr rfl,
    (gapE2_2_sign_concrete _ hm).2.1.mpr rfl,
    (gapD2_3_sign_concrete _ hm).1.mpr (by norm_num),
    (gapE2_3_sign_concrete _ hm).1.mpr (by norm_num)⟩

theorem mixed_band_eq_low {m : ℕ} (hm : 6 ≤ m) :
    0 < gapD2_1 (32 / 27 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 (32 / 27 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 (32 / 27 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 (32 / 27 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_3 (32 / 27 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapE2_3 (32 / 27 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) = 0 :=
  ⟨(gapD2_1_sign_concrete _ hm).2.2.mpr (by norm_num),
    (gapE2_1_sign_concrete _ hm).2.2.mpr (by norm_num),
    (gapD2_2_sign_concrete _ hm).2.2.mpr (by norm_num),
    (gapE2_2_sign_concrete _ hm).2.2.mpr (by norm_num),
    (gapD2_3_sign_concrete _ hm).2.1.mpr rfl,
    (gapE2_3_sign_concrete _ hm).2.1.mpr rfl⟩

end BandJ2Stage13
