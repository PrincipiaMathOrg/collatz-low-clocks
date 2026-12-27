import Mathlib
import Collatz.Community.Ledger.BandJ2Stage8
import Collatz.Community.Ledger.BandJ2Stage12

/-! Stage18 lean-282e40ac071f: outer regimes of the j=2 sign table,
completing stages 13/15 (mixed bands) and 16/17 (equality boundaries
32/27, 16/9, 8/3). Thresholds satisfy 32/27 < 16/9 < 8/3, so
alpha > 8/3 makes all six gaps negative and alpha < 32/27 makes all
six positive, for m >= 6, t = (2/3)^(m+2); plus concrete-alpha forms
via stage12 alpha_gt_iff/alpha_lt_iff. Concrete CDEA predicate
identification and redundancy gap_other assembly NOT in this file;
persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage18

open BandJ2Stage1 BandJ2Stage8 BandJ2Stage12

theorem all_neg_of_alpha_gt_top {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (h : (8 / 3 : ℝ) < alpha) :
    gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 :=
  ⟨(gapD2_1_sign_concrete alpha hm).1.mpr (by linarith), (gapE2_1_sign_concrete alpha hm).1.mpr (by linarith), (gapD2_2_sign_concrete alpha hm).1.mpr (by linarith), (gapE2_2_sign_concrete alpha hm).1.mpr (by linarith), (gapD2_3_sign_concrete alpha hm).1.mpr (by linarith), (gapE2_3_sign_concrete alpha hm).1.mpr (by linarith)⟩

theorem all_pos_of_alpha_lt_low {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m)
    (h : alpha < (32 / 27 : ℝ)) :
    0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) :=
  ⟨(gapD2_1_sign_concrete alpha hm).2.2.mpr (by linarith), (gapE2_1_sign_concrete alpha hm).2.2.mpr (by linarith), (gapD2_2_sign_concrete alpha hm).2.2.mpr (by linarith), (gapE2_2_sign_concrete alpha hm).2.2.mpr (by linarith), (gapD2_3_sign_concrete alpha hm).2.2.mpr (by linarith), (gapE2_3_sign_concrete alpha hm).2.2.mpr (by linarith)⟩

theorem all_neg_concrete {m a : ℕ} (hm : 6 ≤ m)
    (h : (8 / 3 : ℝ) * (2 / 3) ^ (m + 2) < (1 / 2) ^ a) :
    gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 :=
  all_neg_of_alpha_gt_top hm ((alpha_gt_iff m a).mpr h)

theorem all_pos_concrete {m a : ℕ} (hm : 6 ≤ m)
    (h : (1 / 2 : ℝ) ^ a < (32 / 27) * (2 / 3) ^ (m + 2)) :
    0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) :=
  all_pos_of_alpha_lt_low hm ((alpha_lt_iff m a).mpr h)

end BandJ2Stage18
