import Mathlib
import Collatz.Community.Ledger.BandJ2Stage77

/-! Stage78 lean-282e40ac071f DO NOT SUBMIT until stage77 verdict:
FULL nonstrict corner triples (ACDE nonpos, DEAC and EACD at hi2 at
or below value at c) for all d=1,2,3 at common alpha,t,c, alpha*t<1 form.
Stages72/73 dropped the EACD component; this restores it.
gap_other(hi2) assembly over all pairs/i, concrete predicate,
persistence, gamma and StepOnS are NOT established here. -/
namespace BandJ2Stage78

open BandJ2Stage61 BandJ2Stage71

theorem corner_triples_le_all {alpha t c : ℝ} (ht : 0 < t)
    (h1 : 1 < alpha) (h2 : alpha * t < 1)
    (hc1 : c ≤ 22 / 13 - (32 / 13) * t)
    (hc2 : c ≤ 50 / 47 - (64 / 47) * t)
    (hc3 : c ≤ 118 / 157 - (128 / 157) * t) :
    (gapACDE (-13 / 8) (1 / 4) (3 / 2) 1 alpha (alpha * t) (1 / t) c ≤ 0
      ∧ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) (22 / 13 - (32 / 13) * t)
        ≤ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2) alpha (alpha * t) (22 / 13 - (32 / 13) * t)
        ≤ gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2) alpha (alpha * t) c)
    ∧ (gapACDE (-47 / 16) (1 / 4) (9 / 4) 1 alpha (alpha * t) (1 / t) c ≤ 0
      ∧ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) (50 / 47 - (64 / 47) * t)
        ≤ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4) alpha (alpha * t) (50 / 47 - (64 / 47) * t)
        ≤ gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4) alpha (alpha * t) c)
    ∧ (gapACDE (-157 / 32) (1 / 4) (27 / 8) 1 alpha (alpha * t) (1 / t) c ≤ 0
      ∧ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) (118 / 157 - (128 / 157) * t)
        ≤ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8) alpha (alpha * t) (118 / 157 - (128 / 157) * t)
        ≤ gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8) alpha (alpha * t) c) :=
  ⟨corner_package_le'_2_1 ht h1 h2 hc1,
   corner_package_le'_2_2 ht h1 h2 hc2,
   corner_package_le'_2_3 ht h1 h2 hc3⟩

end BandJ2Stage78
