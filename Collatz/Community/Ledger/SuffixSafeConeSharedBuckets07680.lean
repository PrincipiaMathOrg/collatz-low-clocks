import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w7680 : window sharedOK 7680 32=true := by decide +kernel
private theorem w7712 : window sharedOK 7712 32=true := by decide +kernel
private theorem w7744 : window sharedOK 7744 32=true := by decide +kernel
private theorem w7776 : window sharedOK 7776 32=true := by decide +kernel
private theorem w7808 : window sharedOK 7808 32=true := by decide +kernel
private theorem w7840 : window sharedOK 7840 32=true := by decide +kernel
private theorem w7872 : window sharedOK 7872 32=true := by decide +kernel
private theorem w7904 : window sharedOK 7904 32=true := by decide +kernel
private theorem w7936 : window sharedOK 7936 32=true := by decide +kernel
private theorem w7968 : window sharedOK 7968 32=true := by decide +kernel
private theorem w8000 : window sharedOK 8000 32=true := by decide +kernel
private theorem w8032 : window sharedOK 8032 32=true := by decide +kernel
private theorem w8064 : window sharedOK 8064 32=true := by decide +kernel
private theorem w8096 : window sharedOK 8096 32=true := by decide +kernel
private theorem w8128 : window sharedOK 8128 32=true := by decide +kernel
private theorem w8160 : window sharedOK 8160 32=true := by decide +kernel
private theorem w8192 : window sharedOK 8192 32=true := by decide +kernel
private theorem w8224 : window sharedOK 8224 32=true := by decide +kernel
private theorem w8256 : window sharedOK 8256 32=true := by decide +kernel
private theorem w8288 : window sharedOK 8288 32=true := by decide +kernel
private theorem w8320 : window sharedOK 8320 32=true := by decide +kernel
private theorem w8352 : window sharedOK 8352 32=true := by decide +kernel
private theorem w8384 : window sharedOK 8384 32=true := by decide +kernel
private theorem w8416 : window sharedOK 8416 32=true := by decide +kernel
theorem sharedRange7680 (i : ℕ) (l : 7680 ≤ i) (h : i < 8448) : sharedOK i=true := by
  by_cases b7680 : i < 7712
  · exact inWindow w7680 (by omega) (by omega)
  by_cases b7712 : i < 7744
  · exact inWindow w7712 (by omega) (by omega)
  by_cases b7744 : i < 7776
  · exact inWindow w7744 (by omega) (by omega)
  by_cases b7776 : i < 7808
  · exact inWindow w7776 (by omega) (by omega)
  by_cases b7808 : i < 7840
  · exact inWindow w7808 (by omega) (by omega)
  by_cases b7840 : i < 7872
  · exact inWindow w7840 (by omega) (by omega)
  by_cases b7872 : i < 7904
  · exact inWindow w7872 (by omega) (by omega)
  by_cases b7904 : i < 7936
  · exact inWindow w7904 (by omega) (by omega)
  by_cases b7936 : i < 7968
  · exact inWindow w7936 (by omega) (by omega)
  by_cases b7968 : i < 8000
  · exact inWindow w7968 (by omega) (by omega)
  by_cases b8000 : i < 8032
  · exact inWindow w8000 (by omega) (by omega)
  by_cases b8032 : i < 8064
  · exact inWindow w8032 (by omega) (by omega)
  by_cases b8064 : i < 8096
  · exact inWindow w8064 (by omega) (by omega)
  by_cases b8096 : i < 8128
  · exact inWindow w8096 (by omega) (by omega)
  by_cases b8128 : i < 8160
  · exact inWindow w8128 (by omega) (by omega)
  by_cases b8160 : i < 8192
  · exact inWindow w8160 (by omega) (by omega)
  by_cases b8192 : i < 8224
  · exact inWindow w8192 (by omega) (by omega)
  by_cases b8224 : i < 8256
  · exact inWindow w8224 (by omega) (by omega)
  by_cases b8256 : i < 8288
  · exact inWindow w8256 (by omega) (by omega)
  by_cases b8288 : i < 8320
  · exact inWindow w8288 (by omega) (by omega)
  by_cases b8320 : i < 8352
  · exact inWindow w8320 (by omega) (by omega)
  by_cases b8352 : i < 8384
  · exact inWindow w8352 (by omega) (by omega)
  by_cases b8384 : i < 8416
  · exact inWindow w8384 (by omega) (by omega)
  exact inWindow w8416 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
