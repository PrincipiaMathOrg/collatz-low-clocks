import Mathlib
import Collatz.Community.Ledger.BandJ2Stage86

/-! Stage87 lean-282e40ac071f DO NOT SUBMIT until stage86 verdict:
nine projections of CornerTriplesLE (ACDE nonpos, DEAC/EACD hi2-at-or-
below-c for d=1,2,3). Packaging only; gap_other assembly, concrete
predicate, persistence, gamma, StepOnS NOT established. -/
namespace BandJ2Stage87

open BandJ2Stage61 BandJ2Stage86

theorem acde1_le {alpha t c : ℝ}
    (h : CornerTriplesLE alpha t c) :
    gapACDE (-13 / 8) (1 / 4) (3 / 2) 1 alpha (alpha * t) (1 / t) c ≤ 0 :=
  h.1.1

theorem deac1_le {alpha t c : ℝ}
    (h : CornerTriplesLE alpha t c) :
    gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) (22 / 13 - (32 / 13) * t)
        ≤ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c :=
  h.1.2.1

theorem eacd1_le {alpha t c : ℝ}
    (h : CornerTriplesLE alpha t c) :
    gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2) alpha (alpha * t) (22 / 13 - (32 / 13) * t)
        ≤ gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2) alpha (alpha * t) c :=
  h.1.2.2

theorem acde2_le {alpha t c : ℝ}
    (h : CornerTriplesLE alpha t c) :
    gapACDE (-47 / 16) (1 / 4) (9 / 4) 1 alpha (alpha * t) (1 / t) c ≤ 0 :=
  h.2.1.1

theorem deac2_le {alpha t c : ℝ}
    (h : CornerTriplesLE alpha t c) :
    gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) (50 / 47 - (64 / 47) * t)
        ≤ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c :=
  h.2.1.2.1

theorem eacd2_le {alpha t c : ℝ}
    (h : CornerTriplesLE alpha t c) :
    gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4) alpha (alpha * t) (50 / 47 - (64 / 47) * t)
        ≤ gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4) alpha (alpha * t) c :=
  h.2.1.2.2

theorem acde3_le {alpha t c : ℝ}
    (h : CornerTriplesLE alpha t c) :
    gapACDE (-157 / 32) (1 / 4) (27 / 8) 1 alpha (alpha * t) (1 / t) c ≤ 0 :=
  h.2.2.1

theorem deac3_le {alpha t c : ℝ}
    (h : CornerTriplesLE alpha t c) :
    gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) (118 / 157 - (128 / 157) * t)
        ≤ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c :=
  h.2.2.2.1

theorem eacd3_le {alpha t c : ℝ}
    (h : CornerTriplesLE alpha t c) :
    gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8) alpha (alpha * t) (118 / 157 - (128 / 157) * t)
        ≤ gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8) alpha (alpha * t) c :=
  h.2.2.2.2

end BandJ2Stage87
