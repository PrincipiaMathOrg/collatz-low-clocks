import Collatz.Community.Ledger.SuffixSafeConeAbsentChecker

namespace CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
private theorem p0 : window 0 32=true := by decide +kernel
private theorem p32 : window 32 32=true := by decide +kernel
private theorem p64 : window 64 32=true := by decide +kernel
private theorem p96 : window 96 32=true := by decide +kernel
private theorem p128 : window 128 32=true := by decide +kernel
private theorem p160 : window 160 32=true := by decide +kernel
private theorem p192 : window 192 32=true := by decide +kernel
private theorem p224 : window 224 32=true := by decide +kernel
private theorem p256 : window 256 32=true := by decide +kernel
private theorem p288 : window 288 32=true := by decide +kernel
private theorem p320 : window 320 32=true := by decide +kernel
private theorem p352 : window 352 32=true := by decide +kernel
private theorem p384 : window 384 32=true := by decide +kernel
private theorem p416 : window 416 32=true := by decide +kernel
private theorem p448 : window 448 32=true := by decide +kernel
private theorem p480 : window 480 32=true := by decide +kernel
private theorem p512 : window 512 32=true := by decide +kernel
private theorem p544 : window 544 32=true := by decide +kernel
private theorem p576 : window 576 32=true := by decide +kernel
private theorem p608 : window 608 32=true := by decide +kernel
private theorem p640 : window 640 32=true := by decide +kernel
private theorem p672 : window 672 32=true := by decide +kernel
private theorem p704 : window 704 32=true := by decide +kernel
private theorem p736 : window 736 32=true := by decide +kernel
private theorem p768 : window 768 32=true := by decide +kernel
private theorem p800 : window 800 32=true := by decide +kernel
private theorem p832 : window 832 32=true := by decide +kernel
private theorem p864 : window 864 32=true := by decide +kernel
private theorem p896 : window 896 32=true := by decide +kernel
private theorem p928 : window 928 32=true := by decide +kernel
private theorem p960 : window 960 32=true := by decide +kernel
private theorem p992 : window 992 32=true := by decide +kernel
private theorem p1024 : window 1024 32=true := by decide +kernel
private theorem p1056 : window 1056 32=true := by decide +kernel
private theorem p1088 : window 1088 32=true := by decide +kernel
private theorem p1120 : window 1120 32=true := by decide +kernel
private theorem p1152 : window 1152 32=true := by decide +kernel
private theorem p1184 : window 1184 32=true := by decide +kernel
private theorem p1216 : window 1216 32=true := by decide +kernel
private theorem p1248 : window 1248 32=true := by decide +kernel
private theorem p1280 : window 1280 32=true := by decide +kernel
private theorem p1312 : window 1312 32=true := by decide +kernel
private theorem p1344 : window 1344 32=true := by decide +kernel
private theorem p1376 : window 1376 32=true := by decide +kernel
private theorem p1408 : window 1408 32=true := by decide +kernel
private theorem p1440 : window 1440 32=true := by decide +kernel
private theorem p1472 : window 1472 32=true := by decide +kernel
private theorem p1504 : window 1504 32=true := by decide +kernel
private theorem p1536 : window 1536 32=true := by decide +kernel
private theorem p1568 : window 1568 32=true := by decide +kernel
private theorem p1600 : window 1600 32=true := by decide +kernel
private theorem p1632 : window 1632 32=true := by decide +kernel
private theorem p1664 : window 1664 32=true := by decide +kernel
private theorem p1696 : window 1696 32=true := by decide +kernel
private theorem p1728 : window 1728 32=true := by decide +kernel
private theorem p1760 : window 1760 32=true := by decide +kernel
private theorem p1792 : window 1792 32=true := by decide +kernel
private theorem p1824 : window 1824 32=true := by decide +kernel
private theorem p1856 : window 1856 32=true := by decide +kernel
private theorem p1888 : window 1888 32=true := by decide +kernel
private theorem p1920 : window 1920 32=true := by decide +kernel
private theorem p1952 : window 1952 32=true := by decide +kernel
private theorem p1984 : window 1984 32=true := by decide +kernel
private theorem p2016 : window 2016 32=true := by decide +kernel
theorem priceRange0 (i : ℕ) (low : 0 ≤ i) (high : i < 2048) : checked i=true := by
  by_cases h1024 : i < 1024
  · by_cases h512 : i < 512
    · by_cases h256 : i < 256
      · by_cases h128 : i < 128
        · by_cases h64 : i < 64
          · by_cases h32 : i < 32
            · exact in_window p0 (by omega) (by omega)
            · exact in_window p32 (by omega) (by omega)
          · by_cases h96 : i < 96
            · exact in_window p64 (by omega) (by omega)
            · exact in_window p96 (by omega) (by omega)
        · by_cases h192 : i < 192
          · by_cases h160 : i < 160
            · exact in_window p128 (by omega) (by omega)
            · exact in_window p160 (by omega) (by omega)
          · by_cases h224 : i < 224
            · exact in_window p192 (by omega) (by omega)
            · exact in_window p224 (by omega) (by omega)
      · by_cases h384 : i < 384
        · by_cases h320 : i < 320
          · by_cases h288 : i < 288
            · exact in_window p256 (by omega) (by omega)
            · exact in_window p288 (by omega) (by omega)
          · by_cases h352 : i < 352
            · exact in_window p320 (by omega) (by omega)
            · exact in_window p352 (by omega) (by omega)
        · by_cases h448 : i < 448
          · by_cases h416 : i < 416
            · exact in_window p384 (by omega) (by omega)
            · exact in_window p416 (by omega) (by omega)
          · by_cases h480 : i < 480
            · exact in_window p448 (by omega) (by omega)
            · exact in_window p480 (by omega) (by omega)
    · by_cases h768 : i < 768
      · by_cases h640 : i < 640
        · by_cases h576 : i < 576
          · by_cases h544 : i < 544
            · exact in_window p512 (by omega) (by omega)
            · exact in_window p544 (by omega) (by omega)
          · by_cases h608 : i < 608
            · exact in_window p576 (by omega) (by omega)
            · exact in_window p608 (by omega) (by omega)
        · by_cases h704 : i < 704
          · by_cases h672 : i < 672
            · exact in_window p640 (by omega) (by omega)
            · exact in_window p672 (by omega) (by omega)
          · by_cases h736 : i < 736
            · exact in_window p704 (by omega) (by omega)
            · exact in_window p736 (by omega) (by omega)
      · by_cases h896 : i < 896
        · by_cases h832 : i < 832
          · by_cases h800 : i < 800
            · exact in_window p768 (by omega) (by omega)
            · exact in_window p800 (by omega) (by omega)
          · by_cases h864 : i < 864
            · exact in_window p832 (by omega) (by omega)
            · exact in_window p864 (by omega) (by omega)
        · by_cases h960 : i < 960
          · by_cases h928 : i < 928
            · exact in_window p896 (by omega) (by omega)
            · exact in_window p928 (by omega) (by omega)
          · by_cases h992 : i < 992
            · exact in_window p960 (by omega) (by omega)
            · exact in_window p992 (by omega) (by omega)
  · by_cases h1536 : i < 1536
    · by_cases h1280 : i < 1280
      · by_cases h1152 : i < 1152
        · by_cases h1088 : i < 1088
          · by_cases h1056 : i < 1056
            · exact in_window p1024 (by omega) (by omega)
            · exact in_window p1056 (by omega) (by omega)
          · by_cases h1120 : i < 1120
            · exact in_window p1088 (by omega) (by omega)
            · exact in_window p1120 (by omega) (by omega)
        · by_cases h1216 : i < 1216
          · by_cases h1184 : i < 1184
            · exact in_window p1152 (by omega) (by omega)
            · exact in_window p1184 (by omega) (by omega)
          · by_cases h1248 : i < 1248
            · exact in_window p1216 (by omega) (by omega)
            · exact in_window p1248 (by omega) (by omega)
      · by_cases h1408 : i < 1408
        · by_cases h1344 : i < 1344
          · by_cases h1312 : i < 1312
            · exact in_window p1280 (by omega) (by omega)
            · exact in_window p1312 (by omega) (by omega)
          · by_cases h1376 : i < 1376
            · exact in_window p1344 (by omega) (by omega)
            · exact in_window p1376 (by omega) (by omega)
        · by_cases h1472 : i < 1472
          · by_cases h1440 : i < 1440
            · exact in_window p1408 (by omega) (by omega)
            · exact in_window p1440 (by omega) (by omega)
          · by_cases h1504 : i < 1504
            · exact in_window p1472 (by omega) (by omega)
            · exact in_window p1504 (by omega) (by omega)
    · by_cases h1792 : i < 1792
      · by_cases h1664 : i < 1664
        · by_cases h1600 : i < 1600
          · by_cases h1568 : i < 1568
            · exact in_window p1536 (by omega) (by omega)
            · exact in_window p1568 (by omega) (by omega)
          · by_cases h1632 : i < 1632
            · exact in_window p1600 (by omega) (by omega)
            · exact in_window p1632 (by omega) (by omega)
        · by_cases h1728 : i < 1728
          · by_cases h1696 : i < 1696
            · exact in_window p1664 (by omega) (by omega)
            · exact in_window p1696 (by omega) (by omega)
          · by_cases h1760 : i < 1760
            · exact in_window p1728 (by omega) (by omega)
            · exact in_window p1760 (by omega) (by omega)
      · by_cases h1920 : i < 1920
        · by_cases h1856 : i < 1856
          · by_cases h1824 : i < 1824
            · exact in_window p1792 (by omega) (by omega)
            · exact in_window p1824 (by omega) (by omega)
          · by_cases h1888 : i < 1888
            · exact in_window p1856 (by omega) (by omega)
            · exact in_window p1888 (by omega) (by omega)
        · by_cases h1984 : i < 1984
          · by_cases h1952 : i < 1952
            · exact in_window p1920 (by omega) (by omega)
            · exact in_window p1952 (by omega) (by omega)
          · by_cases h2016 : i < 2016
            · exact in_window p1984 (by omega) (by omega)
            · exact in_window p2016 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices
