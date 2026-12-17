import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w8448 : window sharedOK 8448 32=true := by decide +kernel
private theorem w8480 : window sharedOK 8480 32=true := by decide +kernel
private theorem w8512 : window sharedOK 8512 32=true := by decide +kernel
private theorem w8544 : window sharedOK 8544 32=true := by decide +kernel
private theorem w8576 : window sharedOK 8576 32=true := by decide +kernel
private theorem w8608 : window sharedOK 8608 32=true := by decide +kernel
private theorem w8640 : window sharedOK 8640 32=true := by decide +kernel
private theorem w8672 : window sharedOK 8672 32=true := by decide +kernel
private theorem w8704 : window sharedOK 8704 32=true := by decide +kernel
private theorem w8736 : window sharedOK 8736 32=true := by decide +kernel
private theorem w8768 : window sharedOK 8768 32=true := by decide +kernel
private theorem w8800 : window sharedOK 8800 32=true := by decide +kernel
private theorem w8832 : window sharedOK 8832 32=true := by decide +kernel
private theorem w8864 : window sharedOK 8864 32=true := by decide +kernel
private theorem w8896 : window sharedOK 8896 32=true := by decide +kernel
private theorem w8928 : window sharedOK 8928 32=true := by decide +kernel
private theorem w8960 : window sharedOK 8960 32=true := by decide +kernel
private theorem w8992 : window sharedOK 8992 32=true := by decide +kernel
private theorem w9024 : window sharedOK 9024 32=true := by decide +kernel
private theorem w9056 : window sharedOK 9056 32=true := by decide +kernel
private theorem w9088 : window sharedOK 9088 32=true := by decide +kernel
private theorem w9120 : window sharedOK 9120 32=true := by decide +kernel
private theorem w9152 : window sharedOK 9152 32=true := by decide +kernel
private theorem w9184 : window sharedOK 9184 32=true := by decide +kernel
theorem sharedRange8448 (i : ℕ) (l : 8448 ≤ i) (h : i < 9216) : sharedOK i=true := by
  by_cases b8448 : i < 8480
  · exact inWindow w8448 (by omega) (by omega)
  by_cases b8480 : i < 8512
  · exact inWindow w8480 (by omega) (by omega)
  by_cases b8512 : i < 8544
  · exact inWindow w8512 (by omega) (by omega)
  by_cases b8544 : i < 8576
  · exact inWindow w8544 (by omega) (by omega)
  by_cases b8576 : i < 8608
  · exact inWindow w8576 (by omega) (by omega)
  by_cases b8608 : i < 8640
  · exact inWindow w8608 (by omega) (by omega)
  by_cases b8640 : i < 8672
  · exact inWindow w8640 (by omega) (by omega)
  by_cases b8672 : i < 8704
  · exact inWindow w8672 (by omega) (by omega)
  by_cases b8704 : i < 8736
  · exact inWindow w8704 (by omega) (by omega)
  by_cases b8736 : i < 8768
  · exact inWindow w8736 (by omega) (by omega)
  by_cases b8768 : i < 8800
  · exact inWindow w8768 (by omega) (by omega)
  by_cases b8800 : i < 8832
  · exact inWindow w8800 (by omega) (by omega)
  by_cases b8832 : i < 8864
  · exact inWindow w8832 (by omega) (by omega)
  by_cases b8864 : i < 8896
  · exact inWindow w8864 (by omega) (by omega)
  by_cases b8896 : i < 8928
  · exact inWindow w8896 (by omega) (by omega)
  by_cases b8928 : i < 8960
  · exact inWindow w8928 (by omega) (by omega)
  by_cases b8960 : i < 8992
  · exact inWindow w8960 (by omega) (by omega)
  by_cases b8992 : i < 9024
  · exact inWindow w8992 (by omega) (by omega)
  by_cases b9024 : i < 9056
  · exact inWindow w9024 (by omega) (by omega)
  by_cases b9056 : i < 9088
  · exact inWindow w9056 (by omega) (by omega)
  by_cases b9088 : i < 9120
  · exact inWindow w9088 (by omega) (by omega)
  by_cases b9120 : i < 9152
  · exact inWindow w9120 (by omega) (by omega)
  by_cases b9152 : i < 9184
  · exact inWindow w9152 (by omega) (by omega)
  exact inWindow w9184 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
