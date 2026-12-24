import Collatz.Community.Ledger.SuffixSafeCone10897Tables

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem w0 : window sharedOK 0 32=true := by decide +kernel
private theorem w32 : window sharedOK 32 32=true := by decide +kernel
private theorem w64 : window sharedOK 64 32=true := by decide +kernel
private theorem w96 : window sharedOK 96 32=true := by decide +kernel
private theorem w128 : window sharedOK 128 32=true := by decide +kernel
private theorem w160 : window sharedOK 160 32=true := by decide +kernel
private theorem w192 : window sharedOK 192 32=true := by decide +kernel
private theorem w224 : window sharedOK 224 32=true := by decide +kernel
private theorem w256 : window sharedOK 256 32=true := by decide +kernel
private theorem w288 : window sharedOK 288 32=true := by decide +kernel
private theorem w320 : window sharedOK 320 32=true := by decide +kernel
private theorem w352 : window sharedOK 352 32=true := by decide +kernel
private theorem w384 : window sharedOK 384 32=true := by decide +kernel
private theorem w416 : window sharedOK 416 32=true := by decide +kernel
private theorem w448 : window sharedOK 448 32=true := by decide +kernel
private theorem w480 : window sharedOK 480 32=true := by decide +kernel
private theorem w512 : window sharedOK 512 32=true := by decide +kernel
private theorem w544 : window sharedOK 544 32=true := by decide +kernel
private theorem w576 : window sharedOK 576 32=true := by decide +kernel
private theorem w608 : window sharedOK 608 32=true := by decide +kernel
private theorem w640 : window sharedOK 640 32=true := by decide +kernel
private theorem w672 : window sharedOK 672 32=true := by decide +kernel
private theorem w704 : window sharedOK 704 32=true := by decide +kernel
private theorem w736 : window sharedOK 736 32=true := by decide +kernel
theorem sharedRange0 (i : ℕ) (l : 0 ≤ i) (h : i < 768) : sharedOK i=true := by
  by_cases b0 : i < 32
  · exact inWindow w0 (by omega) (by omega)
  by_cases b32 : i < 64
  · exact inWindow w32 (by omega) (by omega)
  by_cases b64 : i < 96
  · exact inWindow w64 (by omega) (by omega)
  by_cases b96 : i < 128
  · exact inWindow w96 (by omega) (by omega)
  by_cases b128 : i < 160
  · exact inWindow w128 (by omega) (by omega)
  by_cases b160 : i < 192
  · exact inWindow w160 (by omega) (by omega)
  by_cases b192 : i < 224
  · exact inWindow w192 (by omega) (by omega)
  by_cases b224 : i < 256
  · exact inWindow w224 (by omega) (by omega)
  by_cases b256 : i < 288
  · exact inWindow w256 (by omega) (by omega)
  by_cases b288 : i < 320
  · exact inWindow w288 (by omega) (by omega)
  by_cases b320 : i < 352
  · exact inWindow w320 (by omega) (by omega)
  by_cases b352 : i < 384
  · exact inWindow w352 (by omega) (by omega)
  by_cases b384 : i < 416
  · exact inWindow w384 (by omega) (by omega)
  by_cases b416 : i < 448
  · exact inWindow w416 (by omega) (by omega)
  by_cases b448 : i < 480
  · exact inWindow w448 (by omega) (by omega)
  by_cases b480 : i < 512
  · exact inWindow w480 (by omega) (by omega)
  by_cases b512 : i < 544
  · exact inWindow w512 (by omega) (by omega)
  by_cases b544 : i < 576
  · exact inWindow w544 (by omega) (by omega)
  by_cases b576 : i < 608
  · exact inWindow w576 (by omega) (by omega)
  by_cases b608 : i < 640
  · exact inWindow w608 (by omega) (by omega)
  by_cases b640 : i < 672
  · exact inWindow w640 (by omega) (by omega)
  by_cases b672 : i < 704
  · exact inWindow w672 (by omega) (by omega)
  by_cases b704 : i < 736
  · exact inWindow w704 (by omega) (by omega)
  exact inWindow w736 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
