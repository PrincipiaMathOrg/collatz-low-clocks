import Mathlib
import Collatz.Community.Ledger.ThrDScaling

/-! [lean-c] Stage 30 draft for lean-18a4a177c455: dispatch
hcase feeder.  Any case bound AN strictly below the normalized
threshold thrN (stages 27/28 give AN < min ((2z+1/2)/(8z-e1))
((5/2)/(4z-e2)), stage 29 gives the case (iv) antitone form)
feeds the dispatch2 hcase left disjunct min cA cM <= thr when
cA = AN/scale and thr = thrN/scale with scale > 0, via stage 26.
Identification of AN, thrN, scale with the (s,a,delta,D)
parameters is a later stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDCaseThrFeed

open CollatzConjecture.ThrDScaling

theorem min_le_thr_of_case_lt {cA cM thr AN thrN scale : ℝ}
    (hscale : 0 < scale) (hcA : cA = AN / scale)
    (hthr : thr = thrN / scale) (h : AN < thrN) :
    min cA cM ≤ thr :=
  min_le_thr_of_normalized hscale hcA hthr h.le

theorem min_le_thr_of_normalized_min_lt {cA cM thr AN z e1 e2 scale : ℝ}
    (hscale : 0 < scale) (hcA : cA = AN / scale)
    (hthr : thr
      = min ((2 * z + 1 / 2) / (8 * z - e1)) ((5 / 2) / (4 * z - e2))
        / scale)
    (h : AN < min ((2 * z + 1 / 2) / (8 * z - e1))
      ((5 / 2) / (4 * z - e2))) :
    min cA cM ≤ thr :=
  min_le_thr_of_case_lt hscale hcA hthr h

end CollatzConjecture.ThrDCaseThrFeed
