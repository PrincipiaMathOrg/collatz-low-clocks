import Mathlib
import Collatz.Community.Ledger.ThrDNormalizedGt
import Collatz.Community.Ledger.ThrDIdentFeed

/-! [lean-c] Stage 37 draft for lean-18a4a177c455: thr_D lower
bound.  Stage 33 gives normalized min > 5/24 for 2 < z <= 3,
D >= 3; stage 32 identifies thr_D = normalized min / 2^D given
W = z*2^(D+2).  Hence thr_D > (5/24)/2^D.  Identification of z
with z*(D) is a later stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDLowerIdent

open CollatzConjecture.ThrDNormalizedGt
open CollatzConjecture.ThrDIdentFeed

theorem thrD_gt {z W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hz1 : 2 < z) (hz2 : z ≤ 3)
    (hD : 3 ≤ D) :
    (5 / 24) / 2 ^ D
      < min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) := by
  rw [thrD_eq_normalized_div z W D hW]
  have hp : (0 : ℝ) < 2 ^ D := pow_pos (by norm_num) D
  have h := normalized_thr_gt hz1 hz2 hD
  gcongr

end CollatzConjecture.ThrDLowerIdent
