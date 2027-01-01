import Collatz.Community.Ledger.SuffixSafeConeAbsentChecker

namespace CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
private theorem p4096 : window 4096 32=true := by decide +kernel
private theorem p4128 : window 4128 32=true := by decide +kernel
private theorem p4160 : window 4160 32=true := by decide +kernel
private theorem p4192 : window 4192 32=true := by decide +kernel
private theorem p4224 : window 4224 32=true := by decide +kernel
private theorem p4256 : window 4256 32=true := by decide +kernel
private theorem p4288 : window 4288 32=true := by decide +kernel
private theorem p4320 : window 4320 32=true := by decide +kernel
private theorem p4352 : window 4352 32=true := by decide +kernel
private theorem p4384 : window 4384 32=true := by decide +kernel
private theorem p4416 : window 4416 32=true := by decide +kernel
private theorem p4448 : window 4448 32=true := by decide +kernel
private theorem p4480 : window 4480 32=true := by decide +kernel
private theorem p4512 : window 4512 32=true := by decide +kernel
private theorem p4544 : window 4544 32=true := by decide +kernel
private theorem p4576 : window 4576 32=true := by decide +kernel
private theorem p4608 : window 4608 32=true := by decide +kernel
private theorem p4640 : window 4640 32=true := by decide +kernel
private theorem p4672 : window 4672 32=true := by decide +kernel
private theorem p4704 : window 4704 32=true := by decide +kernel
private theorem p4736 : window 4736 32=true := by decide +kernel
private theorem p4768 : window 4768 32=true := by decide +kernel
private theorem p4800 : window 4800 32=true := by decide +kernel
private theorem p4832 : window 4832 32=true := by decide +kernel
private theorem p4864 : window 4864 32=true := by decide +kernel
private theorem p4896 : window 4896 32=true := by decide +kernel
private theorem p4928 : window 4928 32=true := by decide +kernel
private theorem p4960 : window 4960 32=true := by decide +kernel
private theorem p4992 : window 4992 32=true := by decide +kernel
private theorem p5024 : window 5024 32=true := by decide +kernel
private theorem p5056 : window 5056 32=true := by decide +kernel
private theorem p5088 : window 5088 32=true := by decide +kernel
private theorem p5120 : window 5120 32=true := by decide +kernel
private theorem p5152 : window 5152 32=true := by decide +kernel
private theorem p5184 : window 5184 32=true := by decide +kernel
private theorem p5216 : window 5216 32=true := by decide +kernel
private theorem p5248 : window 5248 32=true := by decide +kernel
private theorem p5280 : window 5280 32=true := by decide +kernel
private theorem p5312 : window 5312 32=true := by decide +kernel
private theorem p5344 : window 5344 32=true := by decide +kernel
private theorem p5376 : window 5376 32=true := by decide +kernel
private theorem p5408 : window 5408 32=true := by decide +kernel
private theorem p5440 : window 5440 32=true := by decide +kernel
private theorem p5472 : window 5472 32=true := by decide +kernel
private theorem p5504 : window 5504 32=true := by decide +kernel
private theorem p5536 : window 5536 32=true := by decide +kernel
private theorem p5568 : window 5568 32=true := by decide +kernel
private theorem p5600 : window 5600 32=true := by decide +kernel
private theorem p5632 : window 5632 32=true := by decide +kernel
private theorem p5664 : window 5664 32=true := by decide +kernel
private theorem p5696 : window 5696 32=true := by decide +kernel
private theorem p5728 : window 5728 32=true := by decide +kernel
private theorem p5760 : window 5760 32=true := by decide +kernel
private theorem p5792 : window 5792 32=true := by decide +kernel
private theorem p5824 : window 5824 32=true := by decide +kernel
private theorem p5856 : window 5856 32=true := by decide +kernel
private theorem p5888 : window 5888 32=true := by decide +kernel
private theorem p5920 : window 5920 32=true := by decide +kernel
private theorem p5952 : window 5952 32=true := by decide +kernel
private theorem p5984 : window 5984 32=true := by decide +kernel
private theorem p6016 : window 6016 32=true := by decide +kernel
private theorem p6048 : window 6048 32=true := by decide +kernel
private theorem p6080 : window 6080 32=true := by decide +kernel
private theorem p6112 : window 6112 32=true := by decide +kernel
theorem priceRange4096 (i : ℕ) (low : 4096 ≤ i) (high : i < 6144) : checked i=true := by
  by_cases h5120 : i < 5120
  · by_cases h4608 : i < 4608
    · by_cases h4352 : i < 4352
      · by_cases h4224 : i < 4224
        · by_cases h4160 : i < 4160
          · by_cases h4128 : i < 4128
            · exact in_window p4096 (by omega) (by omega)
            · exact in_window p4128 (by omega) (by omega)
          · by_cases h4192 : i < 4192
            · exact in_window p4160 (by omega) (by omega)
            · exact in_window p4192 (by omega) (by omega)
        · by_cases h4288 : i < 4288
          · by_cases h4256 : i < 4256
            · exact in_window p4224 (by omega) (by omega)
            · exact in_window p4256 (by omega) (by omega)
          · by_cases h4320 : i < 4320
            · exact in_window p4288 (by omega) (by omega)
            · exact in_window p4320 (by omega) (by omega)
      · by_cases h4480 : i < 4480
        · by_cases h4416 : i < 4416
          · by_cases h4384 : i < 4384
            · exact in_window p4352 (by omega) (by omega)
            · exact in_window p4384 (by omega) (by omega)
          · by_cases h4448 : i < 4448
            · exact in_window p4416 (by omega) (by omega)
            · exact in_window p4448 (by omega) (by omega)
        · by_cases h4544 : i < 4544
          · by_cases h4512 : i < 4512
            · exact in_window p4480 (by omega) (by omega)
            · exact in_window p4512 (by omega) (by omega)
          · by_cases h4576 : i < 4576
            · exact in_window p4544 (by omega) (by omega)
            · exact in_window p4576 (by omega) (by omega)
    · by_cases h4864 : i < 4864
      · by_cases h4736 : i < 4736
        · by_cases h4672 : i < 4672
          · by_cases h4640 : i < 4640
            · exact in_window p4608 (by omega) (by omega)
            · exact in_window p4640 (by omega) (by omega)
          · by_cases h4704 : i < 4704
            · exact in_window p4672 (by omega) (by omega)
            · exact in_window p4704 (by omega) (by omega)
        · by_cases h4800 : i < 4800
          · by_cases h4768 : i < 4768
            · exact in_window p4736 (by omega) (by omega)
            · exact in_window p4768 (by omega) (by omega)
          · by_cases h4832 : i < 4832
            · exact in_window p4800 (by omega) (by omega)
            · exact in_window p4832 (by omega) (by omega)
      · by_cases h4992 : i < 4992
        · by_cases h4928 : i < 4928
          · by_cases h4896 : i < 4896
            · exact in_window p4864 (by omega) (by omega)
            · exact in_window p4896 (by omega) (by omega)
          · by_cases h4960 : i < 4960
            · exact in_window p4928 (by omega) (by omega)
            · exact in_window p4960 (by omega) (by omega)
        · by_cases h5056 : i < 5056
          · by_cases h5024 : i < 5024
            · exact in_window p4992 (by omega) (by omega)
            · exact in_window p5024 (by omega) (by omega)
          · by_cases h5088 : i < 5088
            · exact in_window p5056 (by omega) (by omega)
            · exact in_window p5088 (by omega) (by omega)
  · by_cases h5632 : i < 5632
    · by_cases h5376 : i < 5376
      · by_cases h5248 : i < 5248
        · by_cases h5184 : i < 5184
          · by_cases h5152 : i < 5152
            · exact in_window p5120 (by omega) (by omega)
            · exact in_window p5152 (by omega) (by omega)
          · by_cases h5216 : i < 5216
            · exact in_window p5184 (by omega) (by omega)
            · exact in_window p5216 (by omega) (by omega)
        · by_cases h5312 : i < 5312
          · by_cases h5280 : i < 5280
            · exact in_window p5248 (by omega) (by omega)
            · exact in_window p5280 (by omega) (by omega)
          · by_cases h5344 : i < 5344
            · exact in_window p5312 (by omega) (by omega)
            · exact in_window p5344 (by omega) (by omega)
      · by_cases h5504 : i < 5504
        · by_cases h5440 : i < 5440
          · by_cases h5408 : i < 5408
            · exact in_window p5376 (by omega) (by omega)
            · exact in_window p5408 (by omega) (by omega)
          · by_cases h5472 : i < 5472
            · exact in_window p5440 (by omega) (by omega)
            · exact in_window p5472 (by omega) (by omega)
        · by_cases h5568 : i < 5568
          · by_cases h5536 : i < 5536
            · exact in_window p5504 (by omega) (by omega)
            · exact in_window p5536 (by omega) (by omega)
          · by_cases h5600 : i < 5600
            · exact in_window p5568 (by omega) (by omega)
            · exact in_window p5600 (by omega) (by omega)
    · by_cases h5888 : i < 5888
      · by_cases h5760 : i < 5760
        · by_cases h5696 : i < 5696
          · by_cases h5664 : i < 5664
            · exact in_window p5632 (by omega) (by omega)
            · exact in_window p5664 (by omega) (by omega)
          · by_cases h5728 : i < 5728
            · exact in_window p5696 (by omega) (by omega)
            · exact in_window p5728 (by omega) (by omega)
        · by_cases h5824 : i < 5824
          · by_cases h5792 : i < 5792
            · exact in_window p5760 (by omega) (by omega)
            · exact in_window p5792 (by omega) (by omega)
          · by_cases h5856 : i < 5856
            · exact in_window p5824 (by omega) (by omega)
            · exact in_window p5856 (by omega) (by omega)
      · by_cases h6016 : i < 6016
        · by_cases h5952 : i < 5952
          · by_cases h5920 : i < 5920
            · exact in_window p5888 (by omega) (by omega)
            · exact in_window p5920 (by omega) (by omega)
          · by_cases h5984 : i < 5984
            · exact in_window p5952 (by omega) (by omega)
            · exact in_window p5984 (by omega) (by omega)
        · by_cases h6080 : i < 6080
          · by_cases h6048 : i < 6048
            · exact in_window p6016 (by omega) (by omega)
            · exact in_window p6048 (by omega) (by omega)
          · by_cases h6112 : i < 6112
            · exact in_window p6080 (by omega) (by omega)
            · exact in_window p6112 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices
