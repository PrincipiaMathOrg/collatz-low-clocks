import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w768 : window sharedOK 768 32=true := by decide +kernel
private theorem w800 : window sharedOK 800 32=true := by decide +kernel
private theorem w832 : window sharedOK 832 32=true := by decide +kernel
private theorem w864 : window sharedOK 864 32=true := by decide +kernel
private theorem w896 : window sharedOK 896 32=true := by decide +kernel
private theorem w928 : window sharedOK 928 32=true := by decide +kernel
private theorem w960 : window sharedOK 960 32=true := by decide +kernel
private theorem w992 : window sharedOK 992 32=true := by decide +kernel
private theorem w1024 : window sharedOK 1024 32=true := by decide +kernel
private theorem w1056 : window sharedOK 1056 32=true := by decide +kernel
private theorem w1088 : window sharedOK 1088 32=true := by decide +kernel
private theorem w1120 : window sharedOK 1120 32=true := by decide +kernel
private theorem w1152 : window sharedOK 1152 32=true := by decide +kernel
private theorem w1184 : window sharedOK 1184 32=true := by decide +kernel
private theorem w1216 : window sharedOK 1216 32=true := by decide +kernel
private theorem w1248 : window sharedOK 1248 32=true := by decide +kernel
private theorem w1280 : window sharedOK 1280 32=true := by decide +kernel
private theorem w1312 : window sharedOK 1312 32=true := by decide +kernel
private theorem w1344 : window sharedOK 1344 32=true := by decide +kernel
private theorem w1376 : window sharedOK 1376 32=true := by decide +kernel
private theorem w1408 : window sharedOK 1408 32=true := by decide +kernel
private theorem w1440 : window sharedOK 1440 32=true := by decide +kernel
private theorem w1472 : window sharedOK 1472 32=true := by decide +kernel
private theorem w1504 : window sharedOK 1504 32=true := by decide +kernel
theorem sharedRange768 (i : ℕ) (l : 768 ≤ i) (h : i < 1536) : sharedOK i=true := by
  by_cases b768 : i < 800
  · exact inWindow w768 (by omega) (by omega)
  by_cases b800 : i < 832
  · exact inWindow w800 (by omega) (by omega)
  by_cases b832 : i < 864
  · exact inWindow w832 (by omega) (by omega)
  by_cases b864 : i < 896
  · exact inWindow w864 (by omega) (by omega)
  by_cases b896 : i < 928
  · exact inWindow w896 (by omega) (by omega)
  by_cases b928 : i < 960
  · exact inWindow w928 (by omega) (by omega)
  by_cases b960 : i < 992
  · exact inWindow w960 (by omega) (by omega)
  by_cases b992 : i < 1024
  · exact inWindow w992 (by omega) (by omega)
  by_cases b1024 : i < 1056
  · exact inWindow w1024 (by omega) (by omega)
  by_cases b1056 : i < 1088
  · exact inWindow w1056 (by omega) (by omega)
  by_cases b1088 : i < 1120
  · exact inWindow w1088 (by omega) (by omega)
  by_cases b1120 : i < 1152
  · exact inWindow w1120 (by omega) (by omega)
  by_cases b1152 : i < 1184
  · exact inWindow w1152 (by omega) (by omega)
  by_cases b1184 : i < 1216
  · exact inWindow w1184 (by omega) (by omega)
  by_cases b1216 : i < 1248
  · exact inWindow w1216 (by omega) (by omega)
  by_cases b1248 : i < 1280
  · exact inWindow w1248 (by omega) (by omega)
  by_cases b1280 : i < 1312
  · exact inWindow w1280 (by omega) (by omega)
  by_cases b1312 : i < 1344
  · exact inWindow w1312 (by omega) (by omega)
  by_cases b1344 : i < 1376
  · exact inWindow w1344 (by omega) (by omega)
  by_cases b1376 : i < 1408
  · exact inWindow w1376 (by omega) (by omega)
  by_cases b1408 : i < 1440
  · exact inWindow w1408 (by omega) (by omega)
  by_cases b1440 : i < 1472
  · exact inWindow w1440 (by omega) (by omega)
  by_cases b1472 : i < 1504
  · exact inWindow w1472 (by omega) (by omega)
  exact inWindow w1504 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
