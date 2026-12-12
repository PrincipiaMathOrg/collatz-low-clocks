import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w4608 : window smallOK 4608 32=true := by decide +kernel
private theorem w4640 : window smallOK 4640 32=true := by decide +kernel
private theorem w4672 : window smallOK 4672 32=true := by decide +kernel
private theorem w4704 : window smallOK 4704 32=true := by decide +kernel
private theorem w4736 : window smallOK 4736 32=true := by decide +kernel
private theorem w4768 : window smallOK 4768 32=true := by decide +kernel
private theorem w4800 : window smallOK 4800 32=true := by decide +kernel
private theorem w4832 : window smallOK 4832 32=true := by decide +kernel
private theorem w4864 : window smallOK 4864 32=true := by decide +kernel
private theorem w4896 : window smallOK 4896 32=true := by decide +kernel
private theorem w4928 : window smallOK 4928 32=true := by decide +kernel
private theorem w4960 : window smallOK 4960 27=true := by decide +kernel
theorem smallRange4608 (i : ℕ) (l : 4608 ≤ i) (h : i < 4987) : smallOK i=true := by
  by_cases b4608 : i < 4640
  · exact inWindow w4608 (by omega) (by omega)
  by_cases b4640 : i < 4672
  · exact inWindow w4640 (by omega) (by omega)
  by_cases b4672 : i < 4704
  · exact inWindow w4672 (by omega) (by omega)
  by_cases b4704 : i < 4736
  · exact inWindow w4704 (by omega) (by omega)
  by_cases b4736 : i < 4768
  · exact inWindow w4736 (by omega) (by omega)
  by_cases b4768 : i < 4800
  · exact inWindow w4768 (by omega) (by omega)
  by_cases b4800 : i < 4832
  · exact inWindow w4800 (by omega) (by omega)
  by_cases b4832 : i < 4864
  · exact inWindow w4832 (by omega) (by omega)
  by_cases b4864 : i < 4896
  · exact inWindow w4864 (by omega) (by omega)
  by_cases b4896 : i < 4928
  · exact inWindow w4896 (by omega) (by omega)
  by_cases b4928 : i < 4960
  · exact inWindow w4928 (by omega) (by omega)
  exact inWindow w4960 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
