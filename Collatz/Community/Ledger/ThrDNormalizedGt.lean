import Mathlib
import Collatz.Community.Ledger.ThrDStage23
import Collatz.Community.Ledger.ThrDThrLower
import Collatz.Community.Ledger.ThrDNormalizedIdent

/-! [lean-c] Stage 33 draft for lean-18a4a177c455: normalized
extremal threshold exceeds 5/24.  For 2 < z <= 3 and D >= 3,
with e1 = (z+9/4)/2^D, e2 = (9/4)/2^D (stage 31 bounds
0 < e1 < 8z, 0 < e2 < 4z), stage 18 gives R z below the
normalized min and stage 23 gives 5/24 <= R z.  Hence cases
(i)/(ii) bounds AN < 5/24 (stage 19) are below thr_D*2^D.
Identification of z with z*(D) is a later stage, NOT claimed. -/

namespace CollatzConjecture.ThrDNormalizedGt

open CollatzConjecture.ThrDNormalizedBounds
open CollatzConjecture.ThrDThrLower
open CollatzConjecture.ThrDNormalizedIdent

theorem normalized_thr_gt {z : ℝ} {D : ℕ}
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hD : 3 ≤ D) :
    5 / 24 < min ((2 * z + 1 / 2) / (8 * z - (z + 9 / 4) / 2 ^ D))
      ((5 / 2) / (4 * z - (9 / 4) / 2 ^ D)) := by
  obtain ⟨he1, hd1, he2, hd2⟩ := e1_e2_bounds hz1 hD
  have h1 : (5 : ℝ) / 24 ≤ R z := (R_bounds hz1 hz2).1
  have h2 := R_lt_normalized_thr (by linarith : (0 : ℝ) < z) he1 hd1 he2 hd2
  linarith

end CollatzConjecture.ThrDNormalizedGt
