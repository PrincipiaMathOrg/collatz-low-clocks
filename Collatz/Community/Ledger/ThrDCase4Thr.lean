import Mathlib
import Collatz.Community.Ledger.ThrDCase4Asm

/-! [lean-c] Stage 29 draft for lean-18a4a177c455: case (iv)
normalized threshold in the e1/e2 form used by stages 18/27/28.
Stage 21 gives min antitone in z with denominators
(8-d)*z-9/4*d and 4*z-9/4*d; the first is 8*z-(d*z+9/4*d),
so with e1 = d*z+9/4*d and e2 = 9/4*d this is exactly the
min ((2z+1/2)/(8z-e1)) ((5/2)/(4z-e2)) shape.  Identification
of z, zstar, d with the (2,1) lattice parameters is a later
stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDCase4Thr

open CollatzConjecture.ThrDCase4Asm

theorem normalized_min_eform (z d : ℝ) :
    min ((2 * z + 1 / 2) / ((8 - d) * z - 9 / 4 * d))
        ((5 / 2) / (4 * z - 9 / 4 * d))
      = min ((2 * z + 1 / 2) / (8 * z - (d * z + 9 / 4 * d)))
          ((5 / 2) / (4 * z - 9 / 4 * d)) := by
  have h1 : (8 - d) * z - 9 / 4 * d = 8 * z - (d * z + 9 / 4 * d) := by ring
  rw [h1]

theorem case_iv_min_antitone_eform {z zstar d : ℝ} (hz : zstar ≤ z)
    (hd : 0 ≤ d)
    (hdenA1 : 0 < (8 - d) * zstar - 9 / 4 * d)
    (hdenA2 : 0 < (8 - d) * z - 9 / 4 * d)
    (hdenM1 : 0 < 4 * zstar - 9 / 4 * d)
    (hdenM2 : 0 < 4 * z - 9 / 4 * d) :
    min ((2 * z + 1 / 2) / (8 * z - (d * z + 9 / 4 * d)))
        ((5 / 2) / (4 * z - 9 / 4 * d))
      ≤ min ((2 * zstar + 1 / 2) / (8 * zstar - (d * zstar + 9 / 4 * d)))
          ((5 / 2) / (4 * zstar - 9 / 4 * d)) := by
  rw [<- normalized_min_eform z d, <- normalized_min_eform zstar d]
  exact case_iv_min_antitone hz hd hdenA1 hdenA2 hdenM1 hdenM2

end CollatzConjecture.ThrDCase4Thr
