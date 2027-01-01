import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w9984 : window sharedOK 9984 32=true := by decide +kernel
private theorem w10016 : window sharedOK 10016 32=true := by decide +kernel
private theorem w10048 : window sharedOK 10048 32=true := by decide +kernel
private theorem w10080 : window sharedOK 10080 32=true := by decide +kernel
private theorem w10112 : window sharedOK 10112 32=true := by decide +kernel
private theorem w10144 : window sharedOK 10144 32=true := by decide +kernel
private theorem w10176 : window sharedOK 10176 32=true := by decide +kernel
private theorem w10208 : window sharedOK 10208 32=true := by decide +kernel
private theorem w10240 : window sharedOK 10240 32=true := by decide +kernel
private theorem w10272 : window sharedOK 10272 32=true := by decide +kernel
private theorem w10304 : window sharedOK 10304 32=true := by decide +kernel
private theorem w10336 : window sharedOK 10336 32=true := by decide +kernel
private theorem w10368 : window sharedOK 10368 32=true := by decide +kernel
private theorem w10400 : window sharedOK 10400 32=true := by decide +kernel
private theorem w10432 : window sharedOK 10432 32=true := by decide +kernel
private theorem w10464 : window sharedOK 10464 32=true := by decide +kernel
private theorem w10496 : window sharedOK 10496 32=true := by decide +kernel
private theorem w10528 : window sharedOK 10528 32=true := by decide +kernel
private theorem w10560 : window sharedOK 10560 32=true := by decide +kernel
private theorem w10592 : window sharedOK 10592 32=true := by decide +kernel
private theorem w10624 : window sharedOK 10624 32=true := by decide +kernel
private theorem w10656 : window sharedOK 10656 32=true := by decide +kernel
private theorem w10688 : window sharedOK 10688 32=true := by decide +kernel
private theorem w10720 : window sharedOK 10720 32=true := by decide +kernel
theorem sharedRange9984 (i : ℕ) (l : 9984 ≤ i) (h : i < 10752) : sharedOK i=true := by
  by_cases b9984 : i < 10016
  · exact inWindow w9984 (by omega) (by omega)
  by_cases b10016 : i < 10048
  · exact inWindow w10016 (by omega) (by omega)
  by_cases b10048 : i < 10080
  · exact inWindow w10048 (by omega) (by omega)
  by_cases b10080 : i < 10112
  · exact inWindow w10080 (by omega) (by omega)
  by_cases b10112 : i < 10144
  · exact inWindow w10112 (by omega) (by omega)
  by_cases b10144 : i < 10176
  · exact inWindow w10144 (by omega) (by omega)
  by_cases b10176 : i < 10208
  · exact inWindow w10176 (by omega) (by omega)
  by_cases b10208 : i < 10240
  · exact inWindow w10208 (by omega) (by omega)
  by_cases b10240 : i < 10272
  · exact inWindow w10240 (by omega) (by omega)
  by_cases b10272 : i < 10304
  · exact inWindow w10272 (by omega) (by omega)
  by_cases b10304 : i < 10336
  · exact inWindow w10304 (by omega) (by omega)
  by_cases b10336 : i < 10368
  · exact inWindow w10336 (by omega) (by omega)
  by_cases b10368 : i < 10400
  · exact inWindow w10368 (by omega) (by omega)
  by_cases b10400 : i < 10432
  · exact inWindow w10400 (by omega) (by omega)
  by_cases b10432 : i < 10464
  · exact inWindow w10432 (by omega) (by omega)
  by_cases b10464 : i < 10496
  · exact inWindow w10464 (by omega) (by omega)
  by_cases b10496 : i < 10528
  · exact inWindow w10496 (by omega) (by omega)
  by_cases b10528 : i < 10560
  · exact inWindow w10528 (by omega) (by omega)
  by_cases b10560 : i < 10592
  · exact inWindow w10560 (by omega) (by omega)
  by_cases b10592 : i < 10624
  · exact inWindow w10592 (by omega) (by omega)
  by_cases b10624 : i < 10656
  · exact inWindow w10624 (by omega) (by omega)
  by_cases b10656 : i < 10688
  · exact inWindow w10656 (by omega) (by omega)
  by_cases b10688 : i < 10720
  · exact inWindow w10688 (by omega) (by omega)
  exact inWindow w10720 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
