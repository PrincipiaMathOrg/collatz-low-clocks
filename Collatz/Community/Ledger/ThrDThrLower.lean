import Mathlib
import Collatz.Community.Ledger.ThrDStage23
import Collatz.Community.Ledger.ThrDThrBounds

/-! [lean-c] Stage 18 draft for lean-18a4a177c455: normalized
threshold lower bound.  If the normalized extremal threshold is
min((2z+1/2)/(8z-e1), (5/2)/(4z-e2)) with positive corrections
e1 < 8z, e2 < 4z, then R z is strictly below it (paper:
thr_D * 2^D > R(z*)).  Identification of e1, e2 with
(z+9/4)2^-D, (9/4)2^-D and case dispatch are later stages,
NOT claimed here. -/

namespace CollatzConjecture.ThrDThrLower

open CollatzConjecture.ThrDNormalizedBounds
open CollatzConjecture.ThrDThrBounds

theorem R_lt_normalized_thr {z e1 e2 : ℝ} (hz : 0 < z)
    (he1 : 0 < e1) (hd1 : e1 < 8 * z) (he2 : 0 < e2) (hd2 : e2 < 4 * z) :
    R z < min ((2 * z + 1 / 2) / (8 * z - e1)) ((5 / 2) / (4 * z - e2)) :=
  R_lt_min_norm hz he1 hd1 he2 hd2

/-- Hence any normalized candidate bound at most R z is strictly
below the normalized extremal threshold. -/
theorem lt_normalized_thr_of_le_R {z e1 e2 x : ℝ} (hz : 0 < z)
    (he1 : 0 < e1) (hd1 : e1 < 8 * z) (he2 : 0 < e2) (hd2 : e2 < 4 * z)
    (hx : x ≤ R z) :
    x < min ((2 * z + 1 / 2) / (8 * z - e1)) ((5 / 2) / (4 * z - e2)) :=
  lt_of_le_of_lt hx (R_lt_normalized_thr hz he1 hd1 he2 hd2)

end CollatzConjecture.ThrDThrLower
