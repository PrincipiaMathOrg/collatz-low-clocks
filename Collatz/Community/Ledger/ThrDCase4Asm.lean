import Mathlib
import Collatz.Community.Ledger.ThrDCase34

/-! [lean-c] Stage 21 draft for lean-18a4a177c455: case (iv)
(s=2,a=1) assembly.  The normalized min(c_A, c_M) is antitone in
z (stage 8), so at z ≥ z* it is at most its value at z*, the
normalized extremal threshold.  Identification of z, z*, d with
the (2,1) lattice parameters is a later stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDCase4Asm

open CollatzConjecture.ThrDCase34

theorem case_iv_min_antitone {z zstar d : ℝ} (hz : zstar ≤ z)
    (hd : 0 ≤ d)
    (hdenA1 : 0 < (8 - d) * zstar - 9 / 4 * d)
    (hdenA2 : 0 < (8 - d) * z - 9 / 4 * d)
    (hdenM1 : 0 < 4 * zstar - 9 / 4 * d)
    (hdenM2 : 0 < 4 * z - 9 / 4 * d) :
    min ((2 * z + 1 / 2) / ((8 - d) * z - 9 / 4 * d))
        ((5 / 2) / (4 * z - 9 / 4 * d))
      ≤ min ((2 * zstar + 1 / 2) / ((8 - d) * zstar - 9 / 4 * d))
          ((5 / 2) / (4 * zstar - 9 / 4 * d)) :=
  min_le_min (cA_norm_antitone hz hd hdenA1 hdenA2)
    (cM_norm_antitone hz hdenM1 hdenM2)

end CollatzConjecture.ThrDCase4Asm
