import Mathlib
import Collatz.Community.Ledger.BandJ2Stage67

/-! Stage68 lean-282e40ac071f DO NOT SUBMIT until stage67 verdict:
combined j=2, i=2 corner package: for 1 < alpha < 1/t and
c < hi2, the ACDE gap at c is negative while each DEAC/EACD gap
at hi2 is strictly below its value at c.  This is the exact
corner configuration the redundancy argument consumes at j=2;
the gap_other(hi2)<0 assembly over all pairs/i, concrete
predicate, persistence, gamma and StepOnS are NOT established
here. -/
namespace BandJ2Stage68

open BandJ2Stage61 BandJ2Stage64 BandJ2Stage67

theorem corner_package_2_1 {alpha t c : ℝ} (ht : t ≠ 0)
    (h1 : 1 < alpha) (h2 : alpha < 1 / t)
    (hc : c < 22 / 13 - (32 / 13) * t) :
    gapACDE (-13 / 8) (1 / 4) (3 / 2) 1 alpha (alpha * t) (1 / t) c < 0
      ∧ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t)
          (22 / 13 - (32 / 13) * t)
        < gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2)
          alpha (alpha * t) (22 / 13 - (32 / 13) * t)
        < gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2)
          alpha (alpha * t) c :=
  ⟨gapACDE_2_1_neg_below_hi2 ht h2 hc,
   gapDEAC_2_1_strictAnti h1 hc, gapEACD_2_1_strictAnti h1 hc⟩

theorem corner_package_2_2 {alpha t c : ℝ} (ht : t ≠ 0)
    (h1 : 1 < alpha) (h2 : alpha < 1 / t)
    (hc : c < 50 / 47 - (64 / 47) * t) :
    gapACDE (-47 / 16) (1 / 4) (9 / 4) 1 alpha (alpha * t) (1 / t) c < 0
      ∧ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t)
          (50 / 47 - (64 / 47) * t)
        < gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4)
          alpha (alpha * t) (50 / 47 - (64 / 47) * t)
        < gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4)
          alpha (alpha * t) c :=
  ⟨gapACDE_2_2_neg_below_hi2 ht h2 hc,
   gapDEAC_2_2_strictAnti h1 hc, gapEACD_2_2_strictAnti h1 hc⟩

theorem corner_package_2_3 {alpha t c : ℝ} (ht : t ≠ 0)
    (h1 : 1 < alpha) (h2 : alpha < 1 / t)
    (hc : c < 118 / 157 - (128 / 157) * t) :
    gapACDE (-157 / 32) (1 / 4) (27 / 8) 1 alpha (alpha * t) (1 / t) c < 0
      ∧ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t)
          (118 / 157 - (128 / 157) * t)
        < gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8)
          alpha (alpha * t) (118 / 157 - (128 / 157) * t)
        < gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8)
          alpha (alpha * t) c :=
  ⟨gapACDE_2_3_neg_below_hi2 ht h2 hc,
   gapDEAC_2_3_strictAnti h1 hc, gapEACD_2_3_strictAnti h1 hc⟩

end BandJ2Stage68
