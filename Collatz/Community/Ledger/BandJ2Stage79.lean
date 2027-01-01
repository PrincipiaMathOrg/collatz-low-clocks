import Mathlib
import Collatz.Community.Ledger.BandJ2Stage78
import Collatz.Community.Ledger.BandJ2Stage75

/-! Stage79 lean-282e40ac071f DO NOT SUBMIT until stage78 verdict:
single-bound full nonstrict corner triples: 0<t<=1/2, 1<alpha,
alpha*t<1 and c <= hi2(d=3) alone imply the full nonstrict triples for all d=1,2,3.
gap_other(hi2) assembly over all pairs/i, concrete predicate,
persistence, gamma and StepOnS are NOT established here. -/
namespace BandJ2Stage79

open BandJ2Stage61 BandJ2Stage75 BandJ2Stage78

theorem corner_triples_le_of_single_bound {alpha t c : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1 / 2)
    (h1 : 1 < alpha) (h2 : alpha * t < 1)
    (hc : c ≤ 118 / 157 - (128 / 157) * t) :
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
  corner_triples_le_all ht h1 h2
    (le_trans hc (le_of_lt (hi2_3_lt_hi2_1 ht.le ht1)))
    (le_trans hc (le_of_lt (hi2_3_lt_hi2_2 ht.le ht1))) hc

end BandJ2Stage79
