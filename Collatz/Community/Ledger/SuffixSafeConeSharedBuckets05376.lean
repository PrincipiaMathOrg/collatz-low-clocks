import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w5376 : window sharedOK 5376 32=true := by decide +kernel
private theorem w5408 : window sharedOK 5408 32=true := by decide +kernel
private theorem w5440 : window sharedOK 5440 32=true := by decide +kernel
private theorem w5472 : window sharedOK 5472 32=true := by decide +kernel
private theorem w5504 : window sharedOK 5504 32=true := by decide +kernel
private theorem w5536 : window sharedOK 5536 32=true := by decide +kernel
private theorem w5568 : window sharedOK 5568 32=true := by decide +kernel
private theorem w5600 : window sharedOK 5600 32=true := by decide +kernel
private theorem w5632 : window sharedOK 5632 32=true := by decide +kernel
private theorem w5664 : window sharedOK 5664 32=true := by decide +kernel
private theorem w5696 : window sharedOK 5696 32=true := by decide +kernel
private theorem w5728 : window sharedOK 5728 32=true := by decide +kernel
private theorem w5760 : window sharedOK 5760 32=true := by decide +kernel
private theorem w5792 : window sharedOK 5792 32=true := by decide +kernel
private theorem w5824 : window sharedOK 5824 32=true := by decide +kernel
private theorem w5856 : window sharedOK 5856 32=true := by decide +kernel
private theorem w5888 : window sharedOK 5888 32=true := by decide +kernel
private theorem w5920 : window sharedOK 5920 32=true := by decide +kernel
private theorem w5952 : window sharedOK 5952 32=true := by decide +kernel
private theorem w5984 : window sharedOK 5984 32=true := by decide +kernel
private theorem w6016 : window sharedOK 6016 32=true := by decide +kernel
private theorem w6048 : window sharedOK 6048 32=true := by decide +kernel
private theorem w6080 : window sharedOK 6080 32=true := by decide +kernel
private theorem w6112 : window sharedOK 6112 32=true := by decide +kernel
theorem sharedRange5376 (i : ℕ) (l : 5376 ≤ i) (h : i < 6144) : sharedOK i=true := by
  by_cases b5376 : i < 5408
  · exact inWindow w5376 (by omega) (by omega)
  by_cases b5408 : i < 5440
  · exact inWindow w5408 (by omega) (by omega)
  by_cases b5440 : i < 5472
  · exact inWindow w5440 (by omega) (by omega)
  by_cases b5472 : i < 5504
  · exact inWindow w5472 (by omega) (by omega)
  by_cases b5504 : i < 5536
  · exact inWindow w5504 (by omega) (by omega)
  by_cases b5536 : i < 5568
  · exact inWindow w5536 (by omega) (by omega)
  by_cases b5568 : i < 5600
  · exact inWindow w5568 (by omega) (by omega)
  by_cases b5600 : i < 5632
  · exact inWindow w5600 (by omega) (by omega)
  by_cases b5632 : i < 5664
  · exact inWindow w5632 (by omega) (by omega)
  by_cases b5664 : i < 5696
  · exact inWindow w5664 (by omega) (by omega)
  by_cases b5696 : i < 5728
  · exact inWindow w5696 (by omega) (by omega)
  by_cases b5728 : i < 5760
  · exact inWindow w5728 (by omega) (by omega)
  by_cases b5760 : i < 5792
  · exact inWindow w5760 (by omega) (by omega)
  by_cases b5792 : i < 5824
  · exact inWindow w5792 (by omega) (by omega)
  by_cases b5824 : i < 5856
  · exact inWindow w5824 (by omega) (by omega)
  by_cases b5856 : i < 5888
  · exact inWindow w5856 (by omega) (by omega)
  by_cases b5888 : i < 5920
  · exact inWindow w5888 (by omega) (by omega)
  by_cases b5920 : i < 5952
  · exact inWindow w5920 (by omega) (by omega)
  by_cases b5952 : i < 5984
  · exact inWindow w5952 (by omega) (by omega)
  by_cases b5984 : i < 6016
  · exact inWindow w5984 (by omega) (by omega)
  by_cases b6016 : i < 6048
  · exact inWindow w6016 (by omega) (by omega)
  by_cases b6048 : i < 6080
  · exact inWindow w6048 (by omega) (by omega)
  by_cases b6080 : i < 6112
  · exact inWindow w6080 (by omega) (by omega)
  exact inWindow w6112 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
