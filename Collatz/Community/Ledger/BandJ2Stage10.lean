import Mathlib
import Collatz.Community.Ledger.BandJ2Stage8
import Collatz.Community.Ledger.BandJ2Stage9

/-! Stage10 draft lean-282e40ac071f DO NOT SUBMIT until stage9 landed:
simultaneous j=2 sign/band assembly. If alpha > 8/3 (largest threshold)
all six concrete-t gaps are negative for every m >= 6; if alpha < 32/27
(smallest threshold) all six are positive; on the common band
alpha in [4/3, 16/9] all six sharp band-abs bounds hold at once.
Concrete CDEA predicate identification NOT in this file. -/
namespace BandJ2Stage10

open BandJ2Stage1 BandJ2Stage8 BandJ2Stage9

theorem all_neg_of_alpha_gt {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (ha : (8 / 3 : ℝ) < alpha) :
    gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 :=
  ⟨(gapD2_1_sign_concrete alpha hm).1.mpr (by linarith),
    (gapE2_1_sign_concrete alpha hm).1.mpr (by linarith),
    (gapD2_2_sign_concrete alpha hm).1.mpr (by linarith),
    (gapE2_2_sign_concrete alpha hm).1.mpr (by linarith),
    (gapD2_3_sign_concrete alpha hm).1.mpr (by linarith),
    (gapE2_3_sign_concrete alpha hm).1.mpr (by linarith)⟩

theorem all_pos_of_alpha_lt {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (ha : alpha < (32 / 27 : ℝ)) :
    0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) :=
  ⟨(gapD2_1_sign_concrete alpha hm).2.2.mpr (by linarith),
    (gapE2_1_sign_concrete alpha hm).2.2.mpr (by linarith),
    (gapD2_2_sign_concrete alpha hm).2.2.mpr (by linarith),
    (gapE2_2_sign_concrete alpha hm).2.2.mpr (by linarith),
    (gapD2_3_sign_concrete alpha hm).2.2.mpr (by linarith),
    (gapE2_3_sign_concrete alpha hm).2.2.mpr (by linarith)⟩

theorem band_all {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (hlo : (4 / 3 : ℝ) ≤ alpha) (hhi : alpha ≤ (16 / 9 : ℝ)) :
    |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤ 18 / 13 ∧
      |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤ 2 ∧
      |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤ 54 / 47 ∧
      |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤ 2 ∧
      |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤ 162 / 157 ∧
      |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤ 2 :=
  ⟨gapD2_1_band_abs hm (by linarith) (by linarith),
    gapE2_1_band_abs hm (by linarith) (by linarith),
    gapD2_2_band_abs hm (by linarith) (by linarith),
    gapE2_2_band_abs hm (by linarith) (by linarith),
    gapD2_3_band_abs hm (by linarith) (by linarith),
    gapE2_3_band_abs hm (by linarith) (by linarith)⟩

end BandJ2Stage10
