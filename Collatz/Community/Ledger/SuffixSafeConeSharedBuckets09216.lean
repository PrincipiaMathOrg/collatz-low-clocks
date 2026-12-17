import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w9216 : window sharedOK 9216 32=true := by decide +kernel
private theorem w9248 : window sharedOK 9248 32=true := by decide +kernel
private theorem w9280 : window sharedOK 9280 32=true := by decide +kernel
private theorem w9312 : window sharedOK 9312 32=true := by decide +kernel
private theorem w9344 : window sharedOK 9344 32=true := by decide +kernel
private theorem w9376 : window sharedOK 9376 32=true := by decide +kernel
private theorem w9408 : window sharedOK 9408 32=true := by decide +kernel
private theorem w9440 : window sharedOK 9440 32=true := by decide +kernel
private theorem w9472 : window sharedOK 9472 32=true := by decide +kernel
private theorem w9504 : window sharedOK 9504 32=true := by decide +kernel
private theorem w9536 : window sharedOK 9536 32=true := by decide +kernel
private theorem w9568 : window sharedOK 9568 32=true := by decide +kernel
private theorem w9600 : window sharedOK 9600 32=true := by decide +kernel
private theorem w9632 : window sharedOK 9632 32=true := by decide +kernel
private theorem w9664 : window sharedOK 9664 32=true := by decide +kernel
private theorem w9696 : window sharedOK 9696 32=true := by decide +kernel
private theorem w9728 : window sharedOK 9728 32=true := by decide +kernel
private theorem w9760 : window sharedOK 9760 32=true := by decide +kernel
private theorem w9792 : window sharedOK 9792 32=true := by decide +kernel
private theorem w9824 : window sharedOK 9824 32=true := by decide +kernel
private theorem w9856 : window sharedOK 9856 32=true := by decide +kernel
private theorem w9888 : window sharedOK 9888 32=true := by decide +kernel
private theorem w9920 : window sharedOK 9920 32=true := by decide +kernel
private theorem w9952 : window sharedOK 9952 32=true := by decide +kernel
theorem sharedRange9216 (i : ℕ) (l : 9216 ≤ i) (h : i < 9984) : sharedOK i=true := by
  by_cases b9216 : i < 9248
  · exact inWindow w9216 (by omega) (by omega)
  by_cases b9248 : i < 9280
  · exact inWindow w9248 (by omega) (by omega)
  by_cases b9280 : i < 9312
  · exact inWindow w9280 (by omega) (by omega)
  by_cases b9312 : i < 9344
  · exact inWindow w9312 (by omega) (by omega)
  by_cases b9344 : i < 9376
  · exact inWindow w9344 (by omega) (by omega)
  by_cases b9376 : i < 9408
  · exact inWindow w9376 (by omega) (by omega)
  by_cases b9408 : i < 9440
  · exact inWindow w9408 (by omega) (by omega)
  by_cases b9440 : i < 9472
  · exact inWindow w9440 (by omega) (by omega)
  by_cases b9472 : i < 9504
  · exact inWindow w9472 (by omega) (by omega)
  by_cases b9504 : i < 9536
  · exact inWindow w9504 (by omega) (by omega)
  by_cases b9536 : i < 9568
  · exact inWindow w9536 (by omega) (by omega)
  by_cases b9568 : i < 9600
  · exact inWindow w9568 (by omega) (by omega)
  by_cases b9600 : i < 9632
  · exact inWindow w9600 (by omega) (by omega)
  by_cases b9632 : i < 9664
  · exact inWindow w9632 (by omega) (by omega)
  by_cases b9664 : i < 9696
  · exact inWindow w9664 (by omega) (by omega)
  by_cases b9696 : i < 9728
  · exact inWindow w9696 (by omega) (by omega)
  by_cases b9728 : i < 9760
  · exact inWindow w9728 (by omega) (by omega)
  by_cases b9760 : i < 9792
  · exact inWindow w9760 (by omega) (by omega)
  by_cases b9792 : i < 9824
  · exact inWindow w9792 (by omega) (by omega)
  by_cases b9824 : i < 9856
  · exact inWindow w9824 (by omega) (by omega)
  by_cases b9856 : i < 9888
  · exact inWindow w9856 (by omega) (by omega)
  by_cases b9888 : i < 9920
  · exact inWindow w9888 (by omega) (by omega)
  by_cases b9920 : i < 9952
  · exact inWindow w9920 (by omega) (by omega)
  exact inWindow w9952 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
