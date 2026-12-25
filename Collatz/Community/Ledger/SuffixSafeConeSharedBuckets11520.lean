import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w11520 : window sharedOK 11520 32=true := by decide +kernel
private theorem w11552 : window sharedOK 11552 32=true := by decide +kernel
private theorem w11584 : window sharedOK 11584 32=true := by decide +kernel
private theorem w11616 : window sharedOK 11616 32=true := by decide +kernel
private theorem w11648 : window sharedOK 11648 32=true := by decide +kernel
private theorem w11680 : window sharedOK 11680 32=true := by decide +kernel
private theorem w11712 : window sharedOK 11712 32=true := by decide +kernel
private theorem w11744 : window sharedOK 11744 32=true := by decide +kernel
private theorem w11776 : window sharedOK 11776 32=true := by decide +kernel
private theorem w11808 : window sharedOK 11808 32=true := by decide +kernel
private theorem w11840 : window sharedOK 11840 32=true := by decide +kernel
private theorem w11872 : window sharedOK 11872 32=true := by decide +kernel
private theorem w11904 : window sharedOK 11904 32=true := by decide +kernel
private theorem w11936 : window sharedOK 11936 32=true := by decide +kernel
private theorem w11968 : window sharedOK 11968 32=true := by decide +kernel
private theorem w12000 : window sharedOK 12000 32=true := by decide +kernel
private theorem w12032 : window sharedOK 12032 32=true := by decide +kernel
private theorem w12064 : window sharedOK 12064 7=true := by decide +kernel
theorem sharedRange11520 (i : ℕ) (l : 11520 ≤ i) (h : i < 12071) : sharedOK i=true := by
  by_cases b11520 : i < 11552
  · exact inWindow w11520 (by omega) (by omega)
  by_cases b11552 : i < 11584
  · exact inWindow w11552 (by omega) (by omega)
  by_cases b11584 : i < 11616
  · exact inWindow w11584 (by omega) (by omega)
  by_cases b11616 : i < 11648
  · exact inWindow w11616 (by omega) (by omega)
  by_cases b11648 : i < 11680
  · exact inWindow w11648 (by omega) (by omega)
  by_cases b11680 : i < 11712
  · exact inWindow w11680 (by omega) (by omega)
  by_cases b11712 : i < 11744
  · exact inWindow w11712 (by omega) (by omega)
  by_cases b11744 : i < 11776
  · exact inWindow w11744 (by omega) (by omega)
  by_cases b11776 : i < 11808
  · exact inWindow w11776 (by omega) (by omega)
  by_cases b11808 : i < 11840
  · exact inWindow w11808 (by omega) (by omega)
  by_cases b11840 : i < 11872
  · exact inWindow w11840 (by omega) (by omega)
  by_cases b11872 : i < 11904
  · exact inWindow w11872 (by omega) (by omega)
  by_cases b11904 : i < 11936
  · exact inWindow w11904 (by omega) (by omega)
  by_cases b11936 : i < 11968
  · exact inWindow w11936 (by omega) (by omega)
  by_cases b11968 : i < 12000
  · exact inWindow w11968 (by omega) (by omega)
  by_cases b12000 : i < 12032
  · exact inWindow w12000 (by omega) (by omega)
  by_cases b12032 : i < 12064
  · exact inWindow w12032 (by omega) (by omega)
  exact inWindow w12064 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
