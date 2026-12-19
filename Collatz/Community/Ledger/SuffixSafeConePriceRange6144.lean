import Collatz.Community.Ledger.SuffixSafeConeAbsentChecker

namespace CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
private theorem p6144 : window 6144 32=true := by decide +kernel
private theorem p6176 : window 6176 32=true := by decide +kernel
private theorem p6208 : window 6208 32=true := by decide +kernel
private theorem p6240 : window 6240 32=true := by decide +kernel
private theorem p6272 : window 6272 32=true := by decide +kernel
private theorem p6304 : window 6304 32=true := by decide +kernel
private theorem p6336 : window 6336 32=true := by decide +kernel
private theorem p6368 : window 6368 32=true := by decide +kernel
private theorem p6400 : window 6400 32=true := by decide +kernel
private theorem p6432 : window 6432 32=true := by decide +kernel
private theorem p6464 : window 6464 32=true := by decide +kernel
private theorem p6496 : window 6496 32=true := by decide +kernel
private theorem p6528 : window 6528 32=true := by decide +kernel
private theorem p6560 : window 6560 32=true := by decide +kernel
private theorem p6592 : window 6592 32=true := by decide +kernel
private theorem p6624 : window 6624 32=true := by decide +kernel
private theorem p6656 : window 6656 32=true := by decide +kernel
private theorem p6688 : window 6688 32=true := by decide +kernel
private theorem p6720 : window 6720 32=true := by decide +kernel
private theorem p6752 : window 6752 32=true := by decide +kernel
private theorem p6784 : window 6784 32=true := by decide +kernel
private theorem p6816 : window 6816 32=true := by decide +kernel
private theorem p6848 : window 6848 32=true := by decide +kernel
private theorem p6880 : window 6880 32=true := by decide +kernel
private theorem p6912 : window 6912 32=true := by decide +kernel
private theorem p6944 : window 6944 32=true := by decide +kernel
private theorem p6976 : window 6976 32=true := by decide +kernel
private theorem p7008 : window 7008 32=true := by decide +kernel
private theorem p7040 : window 7040 32=true := by decide +kernel
private theorem p7072 : window 7072 32=true := by decide +kernel
private theorem p7104 : window 7104 32=true := by decide +kernel
private theorem p7136 : window 7136 32=true := by decide +kernel
private theorem p7168 : window 7168 32=true := by decide +kernel
private theorem p7200 : window 7200 32=true := by decide +kernel
private theorem p7232 : window 7232 32=true := by decide +kernel
private theorem p7264 : window 7264 32=true := by decide +kernel
private theorem p7296 : window 7296 32=true := by decide +kernel
private theorem p7328 : window 7328 32=true := by decide +kernel
private theorem p7360 : window 7360 32=true := by decide +kernel
private theorem p7392 : window 7392 32=true := by decide +kernel
private theorem p7424 : window 7424 32=true := by decide +kernel
private theorem p7456 : window 7456 32=true := by decide +kernel
private theorem p7488 : window 7488 32=true := by decide +kernel
private theorem p7520 : window 7520 32=true := by decide +kernel
private theorem p7552 : window 7552 32=true := by decide +kernel
private theorem p7584 : window 7584 32=true := by decide +kernel
private theorem p7616 : window 7616 32=true := by decide +kernel
private theorem p7648 : window 7648 32=true := by decide +kernel
private theorem p7680 : window 7680 32=true := by decide +kernel
private theorem p7712 : window 7712 32=true := by decide +kernel
private theorem p7744 : window 7744 32=true := by decide +kernel
private theorem p7776 : window 7776 32=true := by decide +kernel
private theorem p7808 : window 7808 32=true := by decide +kernel
private theorem p7840 : window 7840 32=true := by decide +kernel
private theorem p7872 : window 7872 32=true := by decide +kernel
private theorem p7904 : window 7904 32=true := by decide +kernel
private theorem p7936 : window 7936 32=true := by decide +kernel
private theorem p7968 : window 7968 32=true := by decide +kernel
private theorem p8000 : window 8000 32=true := by decide +kernel
private theorem p8032 : window 8032 32=true := by decide +kernel
private theorem p8064 : window 8064 32=true := by decide +kernel
private theorem p8096 : window 8096 32=true := by decide +kernel
private theorem p8128 : window 8128 32=true := by decide +kernel
private theorem p8160 : window 8160 31=true := by decide +kernel
theorem priceRange6144 (i : ℕ) (low : 6144 ≤ i) (high : i < 8191) : checked i=true := by
  by_cases h7168 : i < 7168
  · by_cases h6656 : i < 6656
    · by_cases h6400 : i < 6400
      · by_cases h6272 : i < 6272
        · by_cases h6208 : i < 6208
          · by_cases h6176 : i < 6176
            · exact in_window p6144 (by omega) (by omega)
            · exact in_window p6176 (by omega) (by omega)
          · by_cases h6240 : i < 6240
            · exact in_window p6208 (by omega) (by omega)
            · exact in_window p6240 (by omega) (by omega)
        · by_cases h6336 : i < 6336
          · by_cases h6304 : i < 6304
            · exact in_window p6272 (by omega) (by omega)
            · exact in_window p6304 (by omega) (by omega)
          · by_cases h6368 : i < 6368
            · exact in_window p6336 (by omega) (by omega)
            · exact in_window p6368 (by omega) (by omega)
      · by_cases h6528 : i < 6528
        · by_cases h6464 : i < 6464
          · by_cases h6432 : i < 6432
            · exact in_window p6400 (by omega) (by omega)
            · exact in_window p6432 (by omega) (by omega)
          · by_cases h6496 : i < 6496
            · exact in_window p6464 (by omega) (by omega)
            · exact in_window p6496 (by omega) (by omega)
        · by_cases h6592 : i < 6592
          · by_cases h6560 : i < 6560
            · exact in_window p6528 (by omega) (by omega)
            · exact in_window p6560 (by omega) (by omega)
          · by_cases h6624 : i < 6624
            · exact in_window p6592 (by omega) (by omega)
            · exact in_window p6624 (by omega) (by omega)
    · by_cases h6912 : i < 6912
      · by_cases h6784 : i < 6784
        · by_cases h6720 : i < 6720
          · by_cases h6688 : i < 6688
            · exact in_window p6656 (by omega) (by omega)
            · exact in_window p6688 (by omega) (by omega)
          · by_cases h6752 : i < 6752
            · exact in_window p6720 (by omega) (by omega)
            · exact in_window p6752 (by omega) (by omega)
        · by_cases h6848 : i < 6848
          · by_cases h6816 : i < 6816
            · exact in_window p6784 (by omega) (by omega)
            · exact in_window p6816 (by omega) (by omega)
          · by_cases h6880 : i < 6880
            · exact in_window p6848 (by omega) (by omega)
            · exact in_window p6880 (by omega) (by omega)
      · by_cases h7040 : i < 7040
        · by_cases h6976 : i < 6976
          · by_cases h6944 : i < 6944
            · exact in_window p6912 (by omega) (by omega)
            · exact in_window p6944 (by omega) (by omega)
          · by_cases h7008 : i < 7008
            · exact in_window p6976 (by omega) (by omega)
            · exact in_window p7008 (by omega) (by omega)
        · by_cases h7104 : i < 7104
          · by_cases h7072 : i < 7072
            · exact in_window p7040 (by omega) (by omega)
            · exact in_window p7072 (by omega) (by omega)
          · by_cases h7136 : i < 7136
            · exact in_window p7104 (by omega) (by omega)
            · exact in_window p7136 (by omega) (by omega)
  · by_cases h7680 : i < 7680
    · by_cases h7424 : i < 7424
      · by_cases h7296 : i < 7296
        · by_cases h7232 : i < 7232
          · by_cases h7200 : i < 7200
            · exact in_window p7168 (by omega) (by omega)
            · exact in_window p7200 (by omega) (by omega)
          · by_cases h7264 : i < 7264
            · exact in_window p7232 (by omega) (by omega)
            · exact in_window p7264 (by omega) (by omega)
        · by_cases h7360 : i < 7360
          · by_cases h7328 : i < 7328
            · exact in_window p7296 (by omega) (by omega)
            · exact in_window p7328 (by omega) (by omega)
          · by_cases h7392 : i < 7392
            · exact in_window p7360 (by omega) (by omega)
            · exact in_window p7392 (by omega) (by omega)
      · by_cases h7552 : i < 7552
        · by_cases h7488 : i < 7488
          · by_cases h7456 : i < 7456
            · exact in_window p7424 (by omega) (by omega)
            · exact in_window p7456 (by omega) (by omega)
          · by_cases h7520 : i < 7520
            · exact in_window p7488 (by omega) (by omega)
            · exact in_window p7520 (by omega) (by omega)
        · by_cases h7616 : i < 7616
          · by_cases h7584 : i < 7584
            · exact in_window p7552 (by omega) (by omega)
            · exact in_window p7584 (by omega) (by omega)
          · by_cases h7648 : i < 7648
            · exact in_window p7616 (by omega) (by omega)
            · exact in_window p7648 (by omega) (by omega)
    · by_cases h7936 : i < 7936
      · by_cases h7808 : i < 7808
        · by_cases h7744 : i < 7744
          · by_cases h7712 : i < 7712
            · exact in_window p7680 (by omega) (by omega)
            · exact in_window p7712 (by omega) (by omega)
          · by_cases h7776 : i < 7776
            · exact in_window p7744 (by omega) (by omega)
            · exact in_window p7776 (by omega) (by omega)
        · by_cases h7872 : i < 7872
          · by_cases h7840 : i < 7840
            · exact in_window p7808 (by omega) (by omega)
            · exact in_window p7840 (by omega) (by omega)
          · by_cases h7904 : i < 7904
            · exact in_window p7872 (by omega) (by omega)
            · exact in_window p7904 (by omega) (by omega)
      · by_cases h8064 : i < 8064
        · by_cases h8000 : i < 8000
          · by_cases h7968 : i < 7968
            · exact in_window p7936 (by omega) (by omega)
            · exact in_window p7968 (by omega) (by omega)
          · by_cases h8032 : i < 8032
            · exact in_window p8000 (by omega) (by omega)
            · exact in_window p8032 (by omega) (by omega)
        · by_cases h8128 : i < 8128
          · by_cases h8096 : i < 8096
            · exact in_window p8064 (by omega) (by omega)
            · exact in_window p8096 (by omega) (by omega)
          · by_cases h8160 : i < 8160
            · exact in_window p8128 (by omega) (by omega)
            · exact in_window p8160 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices
