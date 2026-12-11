import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w6912 : window sharedOK 6912 32=true := by decide +kernel
private theorem w6944 : window sharedOK 6944 32=true := by decide +kernel
private theorem w6976 : window sharedOK 6976 32=true := by decide +kernel
private theorem w7008 : window sharedOK 7008 32=true := by decide +kernel
private theorem w7040 : window sharedOK 7040 32=true := by decide +kernel
private theorem w7072 : window sharedOK 7072 32=true := by decide +kernel
private theorem w7104 : window sharedOK 7104 32=true := by decide +kernel
private theorem w7136 : window sharedOK 7136 32=true := by decide +kernel
private theorem w7168 : window sharedOK 7168 32=true := by decide +kernel
private theorem w7200 : window sharedOK 7200 32=true := by decide +kernel
private theorem w7232 : window sharedOK 7232 32=true := by decide +kernel
private theorem w7264 : window sharedOK 7264 32=true := by decide +kernel
private theorem w7296 : window sharedOK 7296 32=true := by decide +kernel
private theorem w7328 : window sharedOK 7328 32=true := by decide +kernel
private theorem w7360 : window sharedOK 7360 32=true := by decide +kernel
private theorem w7392 : window sharedOK 7392 32=true := by decide +kernel
private theorem w7424 : window sharedOK 7424 32=true := by decide +kernel
private theorem w7456 : window sharedOK 7456 32=true := by decide +kernel
private theorem w7488 : window sharedOK 7488 32=true := by decide +kernel
private theorem w7520 : window sharedOK 7520 32=true := by decide +kernel
private theorem w7552 : window sharedOK 7552 32=true := by decide +kernel
private theorem w7584 : window sharedOK 7584 32=true := by decide +kernel
private theorem w7616 : window sharedOK 7616 32=true := by decide +kernel
private theorem w7648 : window sharedOK 7648 32=true := by decide +kernel
theorem sharedRange6912 (i : ℕ) (l : 6912 ≤ i) (h : i < 7680) : sharedOK i=true := by
  by_cases b6912 : i < 6944
  · exact inWindow w6912 (by omega) (by omega)
  by_cases b6944 : i < 6976
  · exact inWindow w6944 (by omega) (by omega)
  by_cases b6976 : i < 7008
  · exact inWindow w6976 (by omega) (by omega)
  by_cases b7008 : i < 7040
  · exact inWindow w7008 (by omega) (by omega)
  by_cases b7040 : i < 7072
  · exact inWindow w7040 (by omega) (by omega)
  by_cases b7072 : i < 7104
  · exact inWindow w7072 (by omega) (by omega)
  by_cases b7104 : i < 7136
  · exact inWindow w7104 (by omega) (by omega)
  by_cases b7136 : i < 7168
  · exact inWindow w7136 (by omega) (by omega)
  by_cases b7168 : i < 7200
  · exact inWindow w7168 (by omega) (by omega)
  by_cases b7200 : i < 7232
  · exact inWindow w7200 (by omega) (by omega)
  by_cases b7232 : i < 7264
  · exact inWindow w7232 (by omega) (by omega)
  by_cases b7264 : i < 7296
  · exact inWindow w7264 (by omega) (by omega)
  by_cases b7296 : i < 7328
  · exact inWindow w7296 (by omega) (by omega)
  by_cases b7328 : i < 7360
  · exact inWindow w7328 (by omega) (by omega)
  by_cases b7360 : i < 7392
  · exact inWindow w7360 (by omega) (by omega)
  by_cases b7392 : i < 7424
  · exact inWindow w7392 (by omega) (by omega)
  by_cases b7424 : i < 7456
  · exact inWindow w7424 (by omega) (by omega)
  by_cases b7456 : i < 7488
  · exact inWindow w7456 (by omega) (by omega)
  by_cases b7488 : i < 7520
  · exact inWindow w7488 (by omega) (by omega)
  by_cases b7520 : i < 7552
  · exact inWindow w7520 (by omega) (by omega)
  by_cases b7552 : i < 7584
  · exact inWindow w7552 (by omega) (by omega)
  by_cases b7584 : i < 7616
  · exact inWindow w7584 (by omega) (by omega)
  by_cases b7616 : i < 7648
  · exact inWindow w7616 (by omega) (by omega)
  exact inWindow w7648 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
