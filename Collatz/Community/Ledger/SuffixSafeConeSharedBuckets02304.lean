import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w2304 : window sharedOK 2304 32=true := by decide +kernel
private theorem w2336 : window sharedOK 2336 32=true := by decide +kernel
private theorem w2368 : window sharedOK 2368 32=true := by decide +kernel
private theorem w2400 : window sharedOK 2400 32=true := by decide +kernel
private theorem w2432 : window sharedOK 2432 32=true := by decide +kernel
private theorem w2464 : window sharedOK 2464 32=true := by decide +kernel
private theorem w2496 : window sharedOK 2496 32=true := by decide +kernel
private theorem w2528 : window sharedOK 2528 32=true := by decide +kernel
private theorem w2560 : window sharedOK 2560 32=true := by decide +kernel
private theorem w2592 : window sharedOK 2592 32=true := by decide +kernel
private theorem w2624 : window sharedOK 2624 32=true := by decide +kernel
private theorem w2656 : window sharedOK 2656 32=true := by decide +kernel
private theorem w2688 : window sharedOK 2688 32=true := by decide +kernel
private theorem w2720 : window sharedOK 2720 32=true := by decide +kernel
private theorem w2752 : window sharedOK 2752 32=true := by decide +kernel
private theorem w2784 : window sharedOK 2784 32=true := by decide +kernel
private theorem w2816 : window sharedOK 2816 32=true := by decide +kernel
private theorem w2848 : window sharedOK 2848 32=true := by decide +kernel
private theorem w2880 : window sharedOK 2880 32=true := by decide +kernel
private theorem w2912 : window sharedOK 2912 32=true := by decide +kernel
private theorem w2944 : window sharedOK 2944 32=true := by decide +kernel
private theorem w2976 : window sharedOK 2976 32=true := by decide +kernel
private theorem w3008 : window sharedOK 3008 32=true := by decide +kernel
private theorem w3040 : window sharedOK 3040 32=true := by decide +kernel
theorem sharedRange2304 (i : ℕ) (l : 2304 ≤ i) (h : i < 3072) : sharedOK i=true := by
  by_cases b2304 : i < 2336
  · exact inWindow w2304 (by omega) (by omega)
  by_cases b2336 : i < 2368
  · exact inWindow w2336 (by omega) (by omega)
  by_cases b2368 : i < 2400
  · exact inWindow w2368 (by omega) (by omega)
  by_cases b2400 : i < 2432
  · exact inWindow w2400 (by omega) (by omega)
  by_cases b2432 : i < 2464
  · exact inWindow w2432 (by omega) (by omega)
  by_cases b2464 : i < 2496
  · exact inWindow w2464 (by omega) (by omega)
  by_cases b2496 : i < 2528
  · exact inWindow w2496 (by omega) (by omega)
  by_cases b2528 : i < 2560
  · exact inWindow w2528 (by omega) (by omega)
  by_cases b2560 : i < 2592
  · exact inWindow w2560 (by omega) (by omega)
  by_cases b2592 : i < 2624
  · exact inWindow w2592 (by omega) (by omega)
  by_cases b2624 : i < 2656
  · exact inWindow w2624 (by omega) (by omega)
  by_cases b2656 : i < 2688
  · exact inWindow w2656 (by omega) (by omega)
  by_cases b2688 : i < 2720
  · exact inWindow w2688 (by omega) (by omega)
  by_cases b2720 : i < 2752
  · exact inWindow w2720 (by omega) (by omega)
  by_cases b2752 : i < 2784
  · exact inWindow w2752 (by omega) (by omega)
  by_cases b2784 : i < 2816
  · exact inWindow w2784 (by omega) (by omega)
  by_cases b2816 : i < 2848
  · exact inWindow w2816 (by omega) (by omega)
  by_cases b2848 : i < 2880
  · exact inWindow w2848 (by omega) (by omega)
  by_cases b2880 : i < 2912
  · exact inWindow w2880 (by omega) (by omega)
  by_cases b2912 : i < 2944
  · exact inWindow w2912 (by omega) (by omega)
  by_cases b2944 : i < 2976
  · exact inWindow w2944 (by omega) (by omega)
  by_cases b2976 : i < 3008
  · exact inWindow w2976 (by omega) (by omega)
  by_cases b3008 : i < 3040
  · exact inWindow w3008 (by omega) (by omega)
  exact inWindow w3040 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
