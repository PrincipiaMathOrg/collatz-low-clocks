import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w4608 : window sharedOK 4608 32=true := by decide +kernel
private theorem w4640 : window sharedOK 4640 32=true := by decide +kernel
private theorem w4672 : window sharedOK 4672 32=true := by decide +kernel
private theorem w4704 : window sharedOK 4704 32=true := by decide +kernel
private theorem w4736 : window sharedOK 4736 32=true := by decide +kernel
private theorem w4768 : window sharedOK 4768 32=true := by decide +kernel
private theorem w4800 : window sharedOK 4800 32=true := by decide +kernel
private theorem w4832 : window sharedOK 4832 32=true := by decide +kernel
private theorem w4864 : window sharedOK 4864 32=true := by decide +kernel
private theorem w4896 : window sharedOK 4896 32=true := by decide +kernel
private theorem w4928 : window sharedOK 4928 32=true := by decide +kernel
private theorem w4960 : window sharedOK 4960 32=true := by decide +kernel
private theorem w4992 : window sharedOK 4992 32=true := by decide +kernel
private theorem w5024 : window sharedOK 5024 32=true := by decide +kernel
private theorem w5056 : window sharedOK 5056 32=true := by decide +kernel
private theorem w5088 : window sharedOK 5088 32=true := by decide +kernel
private theorem w5120 : window sharedOK 5120 32=true := by decide +kernel
private theorem w5152 : window sharedOK 5152 32=true := by decide +kernel
private theorem w5184 : window sharedOK 5184 32=true := by decide +kernel
private theorem w5216 : window sharedOK 5216 32=true := by decide +kernel
private theorem w5248 : window sharedOK 5248 32=true := by decide +kernel
private theorem w5280 : window sharedOK 5280 32=true := by decide +kernel
private theorem w5312 : window sharedOK 5312 32=true := by decide +kernel
private theorem w5344 : window sharedOK 5344 32=true := by decide +kernel
theorem sharedRange4608 (i : ℕ) (l : 4608 ≤ i) (h : i < 5376) : sharedOK i=true := by
  by_cases b4608 : i < 4640
  · exact inWindow w4608 (by omega) (by omega)
  by_cases b4640 : i < 4672
  · exact inWindow w4640 (by omega) (by omega)
  by_cases b4672 : i < 4704
  · exact inWindow w4672 (by omega) (by omega)
  by_cases b4704 : i < 4736
  · exact inWindow w4704 (by omega) (by omega)
  by_cases b4736 : i < 4768
  · exact inWindow w4736 (by omega) (by omega)
  by_cases b4768 : i < 4800
  · exact inWindow w4768 (by omega) (by omega)
  by_cases b4800 : i < 4832
  · exact inWindow w4800 (by omega) (by omega)
  by_cases b4832 : i < 4864
  · exact inWindow w4832 (by omega) (by omega)
  by_cases b4864 : i < 4896
  · exact inWindow w4864 (by omega) (by omega)
  by_cases b4896 : i < 4928
  · exact inWindow w4896 (by omega) (by omega)
  by_cases b4928 : i < 4960
  · exact inWindow w4928 (by omega) (by omega)
  by_cases b4960 : i < 4992
  · exact inWindow w4960 (by omega) (by omega)
  by_cases b4992 : i < 5024
  · exact inWindow w4992 (by omega) (by omega)
  by_cases b5024 : i < 5056
  · exact inWindow w5024 (by omega) (by omega)
  by_cases b5056 : i < 5088
  · exact inWindow w5056 (by omega) (by omega)
  by_cases b5088 : i < 5120
  · exact inWindow w5088 (by omega) (by omega)
  by_cases b5120 : i < 5152
  · exact inWindow w5120 (by omega) (by omega)
  by_cases b5152 : i < 5184
  · exact inWindow w5152 (by omega) (by omega)
  by_cases b5184 : i < 5216
  · exact inWindow w5184 (by omega) (by omega)
  by_cases b5216 : i < 5248
  · exact inWindow w5216 (by omega) (by omega)
  by_cases b5248 : i < 5280
  · exact inWindow w5248 (by omega) (by omega)
  by_cases b5280 : i < 5312
  · exact inWindow w5280 (by omega) (by omega)
  by_cases b5312 : i < 5344
  · exact inWindow w5312 (by omega) (by omega)
  exact inWindow w5344 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
