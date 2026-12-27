import Mathlib
import Collatz.Community.Ledger.ThrDStage23
import Collatz.Community.Ledger.ThrDCase34

/-! [lean-c] Stage 20 draft for lean-18a4a177c455: case (iii)
(s=3,a=1) assembly.  If the normalized c_A is at most
A_inf(z3) + corr with corr below the stage-8 gap (1/144 in the
z > 8/3 branch, 5/96 in the z ≤ 8/3 branch), then it is at most
R z, hence below the normalized threshold by stage 18.
Identification of z3, corr with the (3,1) parameters is a later
stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDCase3Asm

open CollatzConjecture.ThrDNormalizedBounds
open CollatzConjecture.ThrDCase34

theorem case_iii_gt_asm {AN corr z z3 : ℝ} (hz1 : 8 / 3 < z)
    (hz2 : z ≤ 3) (hz3 : 3 * z / 4 ≤ z3)
    (hAN : AN ≤ 1 / 8 + 11 / (64 * z3) + corr) (hcorr : corr ≤ 1 / 144) :
    AN ≤ R z := by
  have h := case_iii_gt hz1 hz2 hz3
  linarith [hAN, hcorr, h]

theorem case_iii_le_asm {AN corr z z3 : ℝ} (hz1 : 2 < z)
    (hz2 : z ≤ 8 / 3) (hz3 : 9 * z / 8 ≤ z3)
    (hAN : AN ≤ 1 / 8 + 11 / (64 * z3) + corr) (hcorr : corr ≤ 5 / 96) :
    AN ≤ R z := by
  have h := case_iii_le hz1 hz2 hz3
  linarith [hAN, hcorr, h]

end CollatzConjecture.ThrDCase3Asm
