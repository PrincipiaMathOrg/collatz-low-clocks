import Mathlib
import Collatz.Community.Ledger.SplitMu510PhiTable

/-! [lean-g] Stage of lean-647421c29819: identification
phiBin code = phi[code]/10000 for deep codes [0, 6, 7, 8, 9, 10, 11, 12],
constants exact-verified against audit/thinking_b_mu510_phi10000.txt
(66827 values, min -168650, max 93600). Land3 proof-only fix (land2 e5729037: maxRecDepth on dict indices 816/1154; set_option maxRecDepth 10000):
land1 decide stuck on Rat equality; here the integer dictionary
lookup is proved by decide and the rational arithmetic by norm_num
(no native_decide/axiom). Statements unchanged from land1.
Discharges the hid hypothesis of SplitMu510DeepCorollaries for
these codes. Coverage, return-to-bin, actual score/S/land and
Gamma/persistence NOT established. -/

namespace CollatzConjecture.SplitMu510PhiIdentSmall

open CollatzConjecture.SplitMu510PhiTable

set_option maxRecDepth 10000 in
theorem phiBin_0 : phiBin 0 = ((-89250 : ℤ) : ℚ) / 10000 := by
  have h : (phiIndexList[0]?.bind fun i =>
      CollatzConjecture.SplitMu510PhiDictionary.phiGridDict[i]?) =
      some (-1785 : ℤ) := by decide
  unfold phiBin
  rw [h]
  norm_num

set_option maxRecDepth 10000 in
theorem phiBin_6 : phiBin 6 = ((-58850 : ℤ) : ℚ) / 10000 := by
  have h : (phiIndexList[6]?.bind fun i =>
      CollatzConjecture.SplitMu510PhiDictionary.phiGridDict[i]?) =
      some (-1177 : ℤ) := by decide
  unfold phiBin
  rw [h]
  norm_num

set_option maxRecDepth 10000 in
theorem phiBin_7 : phiBin 7 = ((-28450 : ℤ) : ℚ) / 10000 := by
  have h : (phiIndexList[7]?.bind fun i =>
      CollatzConjecture.SplitMu510PhiDictionary.phiGridDict[i]?) =
      some (-569 : ℤ) := by decide
  unfold phiBin
  rw [h]
  norm_num

set_option maxRecDepth 10000 in
theorem phiBin_8 : phiBin 8 = ((-28450 : ℤ) : ℚ) / 10000 := by
  have h : (phiIndexList[8]?.bind fun i =>
      CollatzConjecture.SplitMu510PhiDictionary.phiGridDict[i]?) =
      some (-569 : ℤ) := by decide
  unfold phiBin
  rw [h]
  norm_num

set_option maxRecDepth 10000 in
theorem phiBin_9 : phiBin 9 = ((-3950 : ℤ) : ℚ) / 10000 := by
  have h : (phiIndexList[9]?.bind fun i =>
      CollatzConjecture.SplitMu510PhiDictionary.phiGridDict[i]?) =
      some (-79 : ℤ) := by decide
  unfold phiBin
  rw [h]
  norm_num

set_option maxRecDepth 10000 in
theorem phiBin_10 : phiBin 10 = ((26450 : ℤ) : ℚ) / 10000 := by
  have h : (phiIndexList[10]?.bind fun i =>
      CollatzConjecture.SplitMu510PhiDictionary.phiGridDict[i]?) =
      some (529 : ℤ) := by decide
  unfold phiBin
  rw [h]
  norm_num

set_option maxRecDepth 10000 in
theorem phiBin_11 : phiBin 11 = ((26450 : ℤ) : ℚ) / 10000 := by
  have h : (phiIndexList[11]?.bind fun i =>
      CollatzConjecture.SplitMu510PhiDictionary.phiGridDict[i]?) =
      some (529 : ℤ) := by decide
  unfold phiBin
  rw [h]
  norm_num

set_option maxRecDepth 10000 in
theorem phiBin_12 : phiBin 12 = ((50950 : ℤ) : ℚ) / 10000 := by
  have h : (phiIndexList[12]?.bind fun i =>
      CollatzConjecture.SplitMu510PhiDictionary.phiGridDict[i]?) =
      some (1019 : ℤ) := by decide
  unfold phiBin
  rw [h]
  norm_num

end CollatzConjecture.SplitMu510PhiIdentSmall
