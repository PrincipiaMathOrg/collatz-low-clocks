import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w10752 : window sharedOK 10752 32=true := by decide +kernel
private theorem w10784 : window sharedOK 10784 32=true := by decide +kernel
private theorem w10816 : window sharedOK 10816 32=true := by decide +kernel
private theorem w10848 : window sharedOK 10848 32=true := by decide +kernel
private theorem w10880 : window sharedOK 10880 32=true := by decide +kernel
private theorem w10912 : window sharedOK 10912 32=true := by decide +kernel
private theorem w10944 : window sharedOK 10944 32=true := by decide +kernel
private theorem w10976 : window sharedOK 10976 32=true := by decide +kernel
private theorem w11008 : window sharedOK 11008 32=true := by decide +kernel
private theorem w11040 : window sharedOK 11040 32=true := by decide +kernel
private theorem w11072 : window sharedOK 11072 32=true := by decide +kernel
private theorem w11104 : window sharedOK 11104 32=true := by decide +kernel
private theorem w11136 : window sharedOK 11136 32=true := by decide +kernel
private theorem w11168 : window sharedOK 11168 32=true := by decide +kernel
private theorem w11200 : window sharedOK 11200 32=true := by decide +kernel
private theorem w11232 : window sharedOK 11232 32=true := by decide +kernel
private theorem w11264 : window sharedOK 11264 32=true := by decide +kernel
private theorem w11296 : window sharedOK 11296 32=true := by decide +kernel
private theorem w11328 : window sharedOK 11328 32=true := by decide +kernel
private theorem w11360 : window sharedOK 11360 32=true := by decide +kernel
private theorem w11392 : window sharedOK 11392 32=true := by decide +kernel
private theorem w11424 : window sharedOK 11424 32=true := by decide +kernel
private theorem w11456 : window sharedOK 11456 32=true := by decide +kernel
private theorem w11488 : window sharedOK 11488 32=true := by decide +kernel
theorem sharedRange10752 (i : ℕ) (l : 10752 ≤ i) (h : i < 11520) : sharedOK i=true := by
  by_cases b10752 : i < 10784
  · exact inWindow w10752 (by omega) (by omega)
  by_cases b10784 : i < 10816
  · exact inWindow w10784 (by omega) (by omega)
  by_cases b10816 : i < 10848
  · exact inWindow w10816 (by omega) (by omega)
  by_cases b10848 : i < 10880
  · exact inWindow w10848 (by omega) (by omega)
  by_cases b10880 : i < 10912
  · exact inWindow w10880 (by omega) (by omega)
  by_cases b10912 : i < 10944
  · exact inWindow w10912 (by omega) (by omega)
  by_cases b10944 : i < 10976
  · exact inWindow w10944 (by omega) (by omega)
  by_cases b10976 : i < 11008
  · exact inWindow w10976 (by omega) (by omega)
  by_cases b11008 : i < 11040
  · exact inWindow w11008 (by omega) (by omega)
  by_cases b11040 : i < 11072
  · exact inWindow w11040 (by omega) (by omega)
  by_cases b11072 : i < 11104
  · exact inWindow w11072 (by omega) (by omega)
  by_cases b11104 : i < 11136
  · exact inWindow w11104 (by omega) (by omega)
  by_cases b11136 : i < 11168
  · exact inWindow w11136 (by omega) (by omega)
  by_cases b11168 : i < 11200
  · exact inWindow w11168 (by omega) (by omega)
  by_cases b11200 : i < 11232
  · exact inWindow w11200 (by omega) (by omega)
  by_cases b11232 : i < 11264
  · exact inWindow w11232 (by omega) (by omega)
  by_cases b11264 : i < 11296
  · exact inWindow w11264 (by omega) (by omega)
  by_cases b11296 : i < 11328
  · exact inWindow w11296 (by omega) (by omega)
  by_cases b11328 : i < 11360
  · exact inWindow w11328 (by omega) (by omega)
  by_cases b11360 : i < 11392
  · exact inWindow w11360 (by omega) (by omega)
  by_cases b11392 : i < 11424
  · exact inWindow w11392 (by omega) (by omega)
  by_cases b11424 : i < 11456
  · exact inWindow w11424 (by omega) (by omega)
  by_cases b11456 : i < 11488
  · exact inWindow w11456 (by omega) (by omega)
  exact inWindow w11488 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
