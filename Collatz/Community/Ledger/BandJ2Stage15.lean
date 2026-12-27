import Mathlib
import Collatz.Community.Ledger.BandJ2Stage12
import Collatz.Community.Ledger.BandJ2Stage13

/-! Stage15 draft lean-282e40ac071f DO NOT SUBMIT until stage13/14 verdicts:
concrete-alpha mixed bands. Via stage12 alpha_gt_iff/alpha_lt_iff/
alpha_eq_iff, hypotheses on (1/2)^a against T*(2/3)^(m+2) give the
stage13 mixed-sign patterns at alpha=(3/2)^(m+2)*(1/2)^a, plus the
alpha=8/3 boundary pattern. Concrete CDEA predicate identification
NOT in this file; persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage15

open BandJ2Stage1 BandJ2Stage12 BandJ2Stage13

theorem mixed_mid_concrete {m a : ℕ} (hm : 6 ≤ m)
    (hlo : (16 / 9 : ℝ) * (2 / 3) ^ (m + 2) < (1 / 2) ^ a)
    (hhi : (1 / 2 : ℝ) ^ a < (8 / 3) * (2 / 3) ^ (m + 2)) :
    0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) < 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) < 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) < 0 :=
  mixed_band_mid hm ((alpha_gt_iff m a).mpr hlo)
    ((alpha_lt_iff m a).mpr hhi)

theorem mixed_low_concrete {m a : ℕ} (hm : 6 ≤ m)
    (hlo : (32 / 27 : ℝ) * (2 / 3) ^ (m + 2) < (1 / 2) ^ a)
    (hhi : (1 / 2 : ℝ) ^ a < (16 / 9) * (2 / 3) ^ (m + 2)) :
    0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      0 < gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      0 < gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) < 0 :=
  mixed_band_low hm ((alpha_gt_iff m a).mpr hlo)
    ((alpha_lt_iff m a).mpr hhi)

end BandJ2Stage15
