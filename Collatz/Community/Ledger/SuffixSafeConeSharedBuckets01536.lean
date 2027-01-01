import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w1536 : window sharedOK 1536 32=true := by decide +kernel
private theorem w1568 : window sharedOK 1568 32=true := by decide +kernel
private theorem w1600 : window sharedOK 1600 32=true := by decide +kernel
private theorem w1632 : window sharedOK 1632 32=true := by decide +kernel
private theorem w1664 : window sharedOK 1664 32=true := by decide +kernel
private theorem w1696 : window sharedOK 1696 32=true := by decide +kernel
private theorem w1728 : window sharedOK 1728 32=true := by decide +kernel
private theorem w1760 : window sharedOK 1760 32=true := by decide +kernel
private theorem w1792 : window sharedOK 1792 32=true := by decide +kernel
private theorem w1824 : window sharedOK 1824 32=true := by decide +kernel
private theorem w1856 : window sharedOK 1856 32=true := by decide +kernel
private theorem w1888 : window sharedOK 1888 32=true := by decide +kernel
private theorem w1920 : window sharedOK 1920 32=true := by decide +kernel
private theorem w1952 : window sharedOK 1952 32=true := by decide +kernel
private theorem w1984 : window sharedOK 1984 32=true := by decide +kernel
private theorem w2016 : window sharedOK 2016 32=true := by decide +kernel
private theorem w2048 : window sharedOK 2048 32=true := by decide +kernel
private theorem w2080 : window sharedOK 2080 32=true := by decide +kernel
private theorem w2112 : window sharedOK 2112 32=true := by decide +kernel
private theorem w2144 : window sharedOK 2144 32=true := by decide +kernel
private theorem w2176 : window sharedOK 2176 32=true := by decide +kernel
private theorem w2208 : window sharedOK 2208 32=true := by decide +kernel
private theorem w2240 : window sharedOK 2240 32=true := by decide +kernel
private theorem w2272 : window sharedOK 2272 32=true := by decide +kernel
theorem sharedRange1536 (i : ℕ) (l : 1536 ≤ i) (h : i < 2304) : sharedOK i=true := by
  by_cases b1536 : i < 1568
  · exact inWindow w1536 (by omega) (by omega)
  by_cases b1568 : i < 1600
  · exact inWindow w1568 (by omega) (by omega)
  by_cases b1600 : i < 1632
  · exact inWindow w1600 (by omega) (by omega)
  by_cases b1632 : i < 1664
  · exact inWindow w1632 (by omega) (by omega)
  by_cases b1664 : i < 1696
  · exact inWindow w1664 (by omega) (by omega)
  by_cases b1696 : i < 1728
  · exact inWindow w1696 (by omega) (by omega)
  by_cases b1728 : i < 1760
  · exact inWindow w1728 (by omega) (by omega)
  by_cases b1760 : i < 1792
  · exact inWindow w1760 (by omega) (by omega)
  by_cases b1792 : i < 1824
  · exact inWindow w1792 (by omega) (by omega)
  by_cases b1824 : i < 1856
  · exact inWindow w1824 (by omega) (by omega)
  by_cases b1856 : i < 1888
  · exact inWindow w1856 (by omega) (by omega)
  by_cases b1888 : i < 1920
  · exact inWindow w1888 (by omega) (by omega)
  by_cases b1920 : i < 1952
  · exact inWindow w1920 (by omega) (by omega)
  by_cases b1952 : i < 1984
  · exact inWindow w1952 (by omega) (by omega)
  by_cases b1984 : i < 2016
  · exact inWindow w1984 (by omega) (by omega)
  by_cases b2016 : i < 2048
  · exact inWindow w2016 (by omega) (by omega)
  by_cases b2048 : i < 2080
  · exact inWindow w2048 (by omega) (by omega)
  by_cases b2080 : i < 2112
  · exact inWindow w2080 (by omega) (by omega)
  by_cases b2112 : i < 2144
  · exact inWindow w2112 (by omega) (by omega)
  by_cases b2144 : i < 2176
  · exact inWindow w2144 (by omega) (by omega)
  by_cases b2176 : i < 2208
  · exact inWindow w2176 (by omega) (by omega)
  by_cases b2208 : i < 2240
  · exact inWindow w2208 (by omega) (by omega)
  by_cases b2240 : i < 2272
  · exact inWindow w2240 (by omega) (by omega)
  exact inWindow w2272 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
