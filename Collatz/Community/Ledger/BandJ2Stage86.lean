import Mathlib
import Collatz.Community.Ledger.BandJ2Stage79

/-! Stage86 lean-282e40ac071f DO NOT SUBMIT until stage85 verdict:
named predicates packaging the full strict (stage74) and nonstrict
(stage79) corner-triple conjunctions for d=1,2,3, with intro lemmas
from the single-bound / three-bound hypotheses. This is definition
packaging only: gap_other(hi2) assembly over all pairs/i, concrete
CDEA predicate identification, persistence, gamma, StepOnS NOT
established here. -/
namespace BandJ2Stage86

open BandJ2Stage61 BandJ2Stage74 BandJ2Stage79

/-- Full nonstrict corner triples at common alpha,t,c. -/
abbrev CornerTriplesLE (alpha t c : ℝ) : Prop :=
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
        ≤ gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8) alpha (alpha * t) c)

/-- Full strict corner triples at common alpha,t,c. -/
abbrev CornerTriplesLT (alpha t c : ℝ) : Prop :=
   (gapACDE (-13 / 8) (1 / 4) (3 / 2) 1 alpha (alpha * t) (1 / t) c < 0
      ∧ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) (22 / 13 - (32 / 13) * t)
        < gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2) alpha (alpha * t) (22 / 13 - (32 / 13) * t)
        < gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2) alpha (alpha * t) c)
    ∧ (gapACDE (-47 / 16) (1 / 4) (9 / 4) 1 alpha (alpha * t) (1 / t) c < 0
      ∧ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) (50 / 47 - (64 / 47) * t)
        < gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4) alpha (alpha * t) (50 / 47 - (64 / 47) * t)
        < gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4) alpha (alpha * t) c)
    ∧ (gapACDE (-157 / 32) (1 / 4) (27 / 8) 1 alpha (alpha * t) (1 / t) c < 0
      ∧ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) (118 / 157 - (128 / 157) * t)
        < gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8) alpha (alpha * t) (118 / 157 - (128 / 157) * t)
        < gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8) alpha (alpha * t) c)

theorem cornerTriplesLE_of_single_bound {alpha t c : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1 / 2)
    (h1 : 1 < alpha) (h2 : alpha * t < 1)
    (hc : c ≤ 118 / 157 - (128 / 157) * t) :
    CornerTriplesLE alpha t c :=
  corner_triples_le_of_single_bound ht ht1 h1 h2 hc

theorem cornerTriplesLT_of_bounds {alpha t c : ℝ} (ht : 0 < t)
    (h1 : 1 < alpha) (h2 : alpha * t < 1)
    (hc1 : c < 22 / 13 - (32 / 13) * t)
    (hc2 : c < 50 / 47 - (64 / 47) * t)
    (hc3 : c < 118 / 157 - (128 / 157) * t) :
    CornerTriplesLT alpha t c :=
  corner_triples_all ht h1 h2 hc1 hc2 hc3

theorem cornerTriplesLE_of_LT {alpha t c : ℝ}
    (h : CornerTriplesLT alpha t c) : CornerTriplesLE alpha t c :=
  ⟨⟨h.1.1.le, h.1.2.1.le, h.1.2.2.le⟩,
   ⟨h.2.1.1.le, h.2.1.2.1.le, h.2.1.2.2.le⟩,
   ⟨h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩⟩

end BandJ2Stage86
