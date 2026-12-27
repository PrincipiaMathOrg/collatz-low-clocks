import Mathlib
import Collatz.Community.Ledger.ThrDCase3Asm
import Collatz.Community.Ledger.ThrDThrLower

/-! [lean-c] Stage 28 draft for lean-18a4a177c455: case (iii)
below the normalized extremal threshold, both z branches.
Stage 20 gives AN <= R z; stage 18 gives R z strictly below
min ((2z+1/2)/(8z-e1)) ((5/2)/(4z-e2)).  Identification of
z, z3, corr, e1, e2 with the (3,1) parameters is a later
stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDCase34Thr

open CollatzConjecture.ThrDCase3Asm
open CollatzConjecture.ThrDThrLower

theorem case_iii_gt_lt_normalized_thr {AN corr z z3 e1 e2 : ℝ}
    (hz1 : 8 / 3 < z) (hz2 : z ≤ 3) (hz3 : 3 * z / 4 ≤ z3)
    (hAN : AN ≤ 1 / 8 + 11 / (64 * z3) + corr) (hcorr : corr ≤ 1 / 144)
    (he1 : 0 < e1) (hd1 : e1 < 8 * z) (he2 : 0 < e2) (hd2 : e2 < 4 * z) :
    AN < min ((2 * z + 1 / 2) / (8 * z - e1)) ((5 / 2) / (4 * z - e2)) := by
  have hz : (0 : ℝ) < z := by linarith
  exact lt_normalized_thr_of_le_R hz he1 hd1 he2 hd2
    (case_iii_gt_asm hz1 hz2 hz3 hAN hcorr)

theorem case_iii_le_lt_normalized_thr {AN corr z z3 e1 e2 : ℝ}
    (hz1 : 2 < z) (hz2 : z ≤ 8 / 3) (hz3 : 9 * z / 8 ≤ z3)
    (hAN : AN ≤ 1 / 8 + 11 / (64 * z3) + corr) (hcorr : corr ≤ 5 / 96)
    (he1 : 0 < e1) (hd1 : e1 < 8 * z) (he2 : 0 < e2) (hd2 : e2 < 4 * z) :
    AN < min ((2 * z + 1 / 2) / (8 * z - e1)) ((5 / 2) / (4 * z - e2)) := by
  have hz : (0 : ℝ) < z := by linarith
  exact lt_normalized_thr_of_le_R hz he1 hd1 he2 hd2
    (case_iii_le_asm hz1 hz2 hz3 hAN hcorr)

end CollatzConjecture.ThrDCase34Thr
