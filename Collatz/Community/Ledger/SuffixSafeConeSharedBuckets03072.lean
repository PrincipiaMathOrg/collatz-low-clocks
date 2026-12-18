import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w3072 : window sharedOK 3072 32=true := by decide +kernel
private theorem w3104 : window sharedOK 3104 32=true := by decide +kernel
private theorem w3136 : window sharedOK 3136 32=true := by decide +kernel
private theorem w3168 : window sharedOK 3168 32=true := by decide +kernel
private theorem w3200 : window sharedOK 3200 32=true := by decide +kernel
private theorem w3232 : window sharedOK 3232 32=true := by decide +kernel
private theorem w3264 : window sharedOK 3264 32=true := by decide +kernel
private theorem w3296 : window sharedOK 3296 32=true := by decide +kernel
private theorem w3328 : window sharedOK 3328 32=true := by decide +kernel
private theorem w3360 : window sharedOK 3360 32=true := by decide +kernel
private theorem w3392 : window sharedOK 3392 32=true := by decide +kernel
private theorem w3424 : window sharedOK 3424 32=true := by decide +kernel
private theorem w3456 : window sharedOK 3456 32=true := by decide +kernel
private theorem w3488 : window sharedOK 3488 32=true := by decide +kernel
private theorem w3520 : window sharedOK 3520 32=true := by decide +kernel
private theorem w3552 : window sharedOK 3552 32=true := by decide +kernel
private theorem w3584 : window sharedOK 3584 32=true := by decide +kernel
private theorem w3616 : window sharedOK 3616 32=true := by decide +kernel
private theorem w3648 : window sharedOK 3648 32=true := by decide +kernel
private theorem w3680 : window sharedOK 3680 32=true := by decide +kernel
private theorem w3712 : window sharedOK 3712 32=true := by decide +kernel
private theorem w3744 : window sharedOK 3744 32=true := by decide +kernel
private theorem w3776 : window sharedOK 3776 32=true := by decide +kernel
private theorem w3808 : window sharedOK 3808 32=true := by decide +kernel
theorem sharedRange3072 (i : ℕ) (l : 3072 ≤ i) (h : i < 3840) : sharedOK i=true := by
  by_cases b3072 : i < 3104
  · exact inWindow w3072 (by omega) (by omega)
  by_cases b3104 : i < 3136
  · exact inWindow w3104 (by omega) (by omega)
  by_cases b3136 : i < 3168
  · exact inWindow w3136 (by omega) (by omega)
  by_cases b3168 : i < 3200
  · exact inWindow w3168 (by omega) (by omega)
  by_cases b3200 : i < 3232
  · exact inWindow w3200 (by omega) (by omega)
  by_cases b3232 : i < 3264
  · exact inWindow w3232 (by omega) (by omega)
  by_cases b3264 : i < 3296
  · exact inWindow w3264 (by omega) (by omega)
  by_cases b3296 : i < 3328
  · exact inWindow w3296 (by omega) (by omega)
  by_cases b3328 : i < 3360
  · exact inWindow w3328 (by omega) (by omega)
  by_cases b3360 : i < 3392
  · exact inWindow w3360 (by omega) (by omega)
  by_cases b3392 : i < 3424
  · exact inWindow w3392 (by omega) (by omega)
  by_cases b3424 : i < 3456
  · exact inWindow w3424 (by omega) (by omega)
  by_cases b3456 : i < 3488
  · exact inWindow w3456 (by omega) (by omega)
  by_cases b3488 : i < 3520
  · exact inWindow w3488 (by omega) (by omega)
  by_cases b3520 : i < 3552
  · exact inWindow w3520 (by omega) (by omega)
  by_cases b3552 : i < 3584
  · exact inWindow w3552 (by omega) (by omega)
  by_cases b3584 : i < 3616
  · exact inWindow w3584 (by omega) (by omega)
  by_cases b3616 : i < 3648
  · exact inWindow w3616 (by omega) (by omega)
  by_cases b3648 : i < 3680
  · exact inWindow w3648 (by omega) (by omega)
  by_cases b3680 : i < 3712
  · exact inWindow w3680 (by omega) (by omega)
  by_cases b3712 : i < 3744
  · exact inWindow w3712 (by omega) (by omega)
  by_cases b3744 : i < 3776
  · exact inWindow w3744 (by omega) (by omega)
  by_cases b3776 : i < 3808
  · exact inWindow w3776 (by omega) (by omega)
  exact inWindow w3808 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
