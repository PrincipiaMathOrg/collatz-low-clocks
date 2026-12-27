import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w6144 : window sharedOK 6144 32=true := by decide +kernel
private theorem w6176 : window sharedOK 6176 32=true := by decide +kernel
private theorem w6208 : window sharedOK 6208 32=true := by decide +kernel
private theorem w6240 : window sharedOK 6240 32=true := by decide +kernel
private theorem w6272 : window sharedOK 6272 32=true := by decide +kernel
private theorem w6304 : window sharedOK 6304 32=true := by decide +kernel
private theorem w6336 : window sharedOK 6336 32=true := by decide +kernel
private theorem w6368 : window sharedOK 6368 32=true := by decide +kernel
private theorem w6400 : window sharedOK 6400 32=true := by decide +kernel
private theorem w6432 : window sharedOK 6432 32=true := by decide +kernel
private theorem w6464 : window sharedOK 6464 32=true := by decide +kernel
private theorem w6496 : window sharedOK 6496 32=true := by decide +kernel
private theorem w6528 : window sharedOK 6528 32=true := by decide +kernel
private theorem w6560 : window sharedOK 6560 32=true := by decide +kernel
private theorem w6592 : window sharedOK 6592 32=true := by decide +kernel
private theorem w6624 : window sharedOK 6624 32=true := by decide +kernel
private theorem w6656 : window sharedOK 6656 32=true := by decide +kernel
private theorem w6688 : window sharedOK 6688 32=true := by decide +kernel
private theorem w6720 : window sharedOK 6720 32=true := by decide +kernel
private theorem w6752 : window sharedOK 6752 32=true := by decide +kernel
private theorem w6784 : window sharedOK 6784 32=true := by decide +kernel
private theorem w6816 : window sharedOK 6816 32=true := by decide +kernel
private theorem w6848 : window sharedOK 6848 32=true := by decide +kernel
private theorem w6880 : window sharedOK 6880 32=true := by decide +kernel
theorem sharedRange6144 (i : ℕ) (l : 6144 ≤ i) (h : i < 6912) : sharedOK i=true := by
  by_cases b6144 : i < 6176
  · exact inWindow w6144 (by omega) (by omega)
  by_cases b6176 : i < 6208
  · exact inWindow w6176 (by omega) (by omega)
  by_cases b6208 : i < 6240
  · exact inWindow w6208 (by omega) (by omega)
  by_cases b6240 : i < 6272
  · exact inWindow w6240 (by omega) (by omega)
  by_cases b6272 : i < 6304
  · exact inWindow w6272 (by omega) (by omega)
  by_cases b6304 : i < 6336
  · exact inWindow w6304 (by omega) (by omega)
  by_cases b6336 : i < 6368
  · exact inWindow w6336 (by omega) (by omega)
  by_cases b6368 : i < 6400
  · exact inWindow w6368 (by omega) (by omega)
  by_cases b6400 : i < 6432
  · exact inWindow w6400 (by omega) (by omega)
  by_cases b6432 : i < 6464
  · exact inWindow w6432 (by omega) (by omega)
  by_cases b6464 : i < 6496
  · exact inWindow w6464 (by omega) (by omega)
  by_cases b6496 : i < 6528
  · exact inWindow w6496 (by omega) (by omega)
  by_cases b6528 : i < 6560
  · exact inWindow w6528 (by omega) (by omega)
  by_cases b6560 : i < 6592
  · exact inWindow w6560 (by omega) (by omega)
  by_cases b6592 : i < 6624
  · exact inWindow w6592 (by omega) (by omega)
  by_cases b6624 : i < 6656
  · exact inWindow w6624 (by omega) (by omega)
  by_cases b6656 : i < 6688
  · exact inWindow w6656 (by omega) (by omega)
  by_cases b6688 : i < 6720
  · exact inWindow w6688 (by omega) (by omega)
  by_cases b6720 : i < 6752
  · exact inWindow w6720 (by omega) (by omega)
  by_cases b6752 : i < 6784
  · exact inWindow w6752 (by omega) (by omega)
  by_cases b6784 : i < 6816
  · exact inWindow w6784 (by omega) (by omega)
  by_cases b6816 : i < 6848
  · exact inWindow w6816 (by omega) (by omega)
  by_cases b6848 : i < 6880
  · exact inWindow w6848 (by omega) (by omega)
  exact inWindow w6880 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
