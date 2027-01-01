import Mathlib
import Collatz.Community.Ledger.SplitMu510PhiTable

/-! [lean-g] Stage of lean-647421c29819: identification
phiBin code = phi[code]/10000 for deep codes [46293, 46294],
constants exact-verified against audit/thinking_b_mu510_phi10000.txt
(66827 values, min -168650, max 93600). BACKUP do-not-submit
until PhiIdentSmall land2 lands; proof pattern: integer dictionary
lookup by decide + norm_num (land1-style Rat decide failed on small
codes, bfebcad7), kernel traversal to index 46294 uncalibrated.
Discharges the hid hypothesis of SplitMu510DeepCorollaries for
these codes. Coverage, return-to-bin, actual score/S/land and
Gamma/persistence NOT established. -/

namespace CollatzConjecture.SplitMu510PhiIdentLarge

open CollatzConjecture.SplitMu510PhiTable

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem phiBin_46293 : phiBin 46293 = ((-113750 : ℤ) : ℚ) / 10000 := by
  have h : (phiIndexList[46293]?.bind fun i =>
      CollatzConjecture.SplitMu510PhiDictionary.phiGridDict[i]?) =
      some (-2275 : ℤ) := by decide
  unfold phiBin
  rw [h]
  norm_num

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem phiBin_46294 : phiBin 46294 = ((-168650 : ℤ) : ℚ) / 10000 := by
  have h : (phiIndexList[46294]?.bind fun i =>
      CollatzConjecture.SplitMu510PhiDictionary.phiGridDict[i]?) =
      some (-3373 : ℤ) := by decide
  unfold phiBin
  rw [h]
  norm_num

end CollatzConjecture.SplitMu510PhiIdentLarge
