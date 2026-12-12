import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w3840 : window sharedOK 3840 32=true := by decide +kernel
private theorem w3872 : window sharedOK 3872 32=true := by decide +kernel
private theorem w3904 : window sharedOK 3904 32=true := by decide +kernel
private theorem w3936 : window sharedOK 3936 32=true := by decide +kernel
private theorem w3968 : window sharedOK 3968 32=true := by decide +kernel
private theorem w4000 : window sharedOK 4000 32=true := by decide +kernel
private theorem w4032 : window sharedOK 4032 32=true := by decide +kernel
private theorem w4064 : window sharedOK 4064 32=true := by decide +kernel
private theorem w4096 : window sharedOK 4096 32=true := by decide +kernel
private theorem w4128 : window sharedOK 4128 32=true := by decide +kernel
private theorem w4160 : window sharedOK 4160 32=true := by decide +kernel
private theorem w4192 : window sharedOK 4192 32=true := by decide +kernel
private theorem w4224 : window sharedOK 4224 32=true := by decide +kernel
private theorem w4256 : window sharedOK 4256 32=true := by decide +kernel
private theorem w4288 : window sharedOK 4288 32=true := by decide +kernel
private theorem w4320 : window sharedOK 4320 32=true := by decide +kernel
private theorem w4352 : window sharedOK 4352 32=true := by decide +kernel
private theorem w4384 : window sharedOK 4384 32=true := by decide +kernel
private theorem w4416 : window sharedOK 4416 32=true := by decide +kernel
private theorem w4448 : window sharedOK 4448 32=true := by decide +kernel
private theorem w4480 : window sharedOK 4480 32=true := by decide +kernel
private theorem w4512 : window sharedOK 4512 32=true := by decide +kernel
private theorem w4544 : window sharedOK 4544 32=true := by decide +kernel
private theorem w4576 : window sharedOK 4576 32=true := by decide +kernel
theorem sharedRange3840 (i : ℕ) (l : 3840 ≤ i) (h : i < 4608) : sharedOK i=true := by
  by_cases b3840 : i < 3872
  · exact inWindow w3840 (by omega) (by omega)
  by_cases b3872 : i < 3904
  · exact inWindow w3872 (by omega) (by omega)
  by_cases b3904 : i < 3936
  · exact inWindow w3904 (by omega) (by omega)
  by_cases b3936 : i < 3968
  · exact inWindow w3936 (by omega) (by omega)
  by_cases b3968 : i < 4000
  · exact inWindow w3968 (by omega) (by omega)
  by_cases b4000 : i < 4032
  · exact inWindow w4000 (by omega) (by omega)
  by_cases b4032 : i < 4064
  · exact inWindow w4032 (by omega) (by omega)
  by_cases b4064 : i < 4096
  · exact inWindow w4064 (by omega) (by omega)
  by_cases b4096 : i < 4128
  · exact inWindow w4096 (by omega) (by omega)
  by_cases b4128 : i < 4160
  · exact inWindow w4128 (by omega) (by omega)
  by_cases b4160 : i < 4192
  · exact inWindow w4160 (by omega) (by omega)
  by_cases b4192 : i < 4224
  · exact inWindow w4192 (by omega) (by omega)
  by_cases b4224 : i < 4256
  · exact inWindow w4224 (by omega) (by omega)
  by_cases b4256 : i < 4288
  · exact inWindow w4256 (by omega) (by omega)
  by_cases b4288 : i < 4320
  · exact inWindow w4288 (by omega) (by omega)
  by_cases b4320 : i < 4352
  · exact inWindow w4320 (by omega) (by omega)
  by_cases b4352 : i < 4384
  · exact inWindow w4352 (by omega) (by omega)
  by_cases b4384 : i < 4416
  · exact inWindow w4384 (by omega) (by omega)
  by_cases b4416 : i < 4448
  · exact inWindow w4416 (by omega) (by omega)
  by_cases b4448 : i < 4480
  · exact inWindow w4448 (by omega) (by omega)
  by_cases b4480 : i < 4512
  · exact inWindow w4480 (by omega) (by omega)
  by_cases b4512 : i < 4544
  · exact inWindow w4512 (by omega) (by omega)
  by_cases b4544 : i < 4576
  · exact inWindow w4544 (by omega) (by omega)
  exact inWindow w4576 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
