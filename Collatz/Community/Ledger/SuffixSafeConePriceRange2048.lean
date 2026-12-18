import Collatz.Community.Ledger.SuffixSafeConeAbsentChecker

namespace CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
private theorem p2048 : window 2048 32=true := by decide +kernel
private theorem p2080 : window 2080 32=true := by decide +kernel
private theorem p2112 : window 2112 32=true := by decide +kernel
private theorem p2144 : window 2144 32=true := by decide +kernel
private theorem p2176 : window 2176 32=true := by decide +kernel
private theorem p2208 : window 2208 32=true := by decide +kernel
private theorem p2240 : window 2240 32=true := by decide +kernel
private theorem p2272 : window 2272 32=true := by decide +kernel
private theorem p2304 : window 2304 32=true := by decide +kernel
private theorem p2336 : window 2336 32=true := by decide +kernel
private theorem p2368 : window 2368 32=true := by decide +kernel
private theorem p2400 : window 2400 32=true := by decide +kernel
private theorem p2432 : window 2432 32=true := by decide +kernel
private theorem p2464 : window 2464 32=true := by decide +kernel
private theorem p2496 : window 2496 32=true := by decide +kernel
private theorem p2528 : window 2528 32=true := by decide +kernel
private theorem p2560 : window 2560 32=true := by decide +kernel
private theorem p2592 : window 2592 32=true := by decide +kernel
private theorem p2624 : window 2624 32=true := by decide +kernel
private theorem p2656 : window 2656 32=true := by decide +kernel
private theorem p2688 : window 2688 32=true := by decide +kernel
private theorem p2720 : window 2720 32=true := by decide +kernel
private theorem p2752 : window 2752 32=true := by decide +kernel
private theorem p2784 : window 2784 32=true := by decide +kernel
private theorem p2816 : window 2816 32=true := by decide +kernel
private theorem p2848 : window 2848 32=true := by decide +kernel
private theorem p2880 : window 2880 32=true := by decide +kernel
private theorem p2912 : window 2912 32=true := by decide +kernel
private theorem p2944 : window 2944 32=true := by decide +kernel
private theorem p2976 : window 2976 32=true := by decide +kernel
private theorem p3008 : window 3008 32=true := by decide +kernel
private theorem p3040 : window 3040 32=true := by decide +kernel
private theorem p3072 : window 3072 32=true := by decide +kernel
private theorem p3104 : window 3104 32=true := by decide +kernel
private theorem p3136 : window 3136 32=true := by decide +kernel
private theorem p3168 : window 3168 32=true := by decide +kernel
private theorem p3200 : window 3200 32=true := by decide +kernel
private theorem p3232 : window 3232 32=true := by decide +kernel
private theorem p3264 : window 3264 32=true := by decide +kernel
private theorem p3296 : window 3296 32=true := by decide +kernel
private theorem p3328 : window 3328 32=true := by decide +kernel
private theorem p3360 : window 3360 32=true := by decide +kernel
private theorem p3392 : window 3392 32=true := by decide +kernel
private theorem p3424 : window 3424 32=true := by decide +kernel
private theorem p3456 : window 3456 32=true := by decide +kernel
private theorem p3488 : window 3488 32=true := by decide +kernel
private theorem p3520 : window 3520 32=true := by decide +kernel
private theorem p3552 : window 3552 32=true := by decide +kernel
private theorem p3584 : window 3584 32=true := by decide +kernel
private theorem p3616 : window 3616 32=true := by decide +kernel
private theorem p3648 : window 3648 32=true := by decide +kernel
private theorem p3680 : window 3680 32=true := by decide +kernel
private theorem p3712 : window 3712 32=true := by decide +kernel
private theorem p3744 : window 3744 32=true := by decide +kernel
private theorem p3776 : window 3776 32=true := by decide +kernel
private theorem p3808 : window 3808 32=true := by decide +kernel
private theorem p3840 : window 3840 32=true := by decide +kernel
private theorem p3872 : window 3872 32=true := by decide +kernel
private theorem p3904 : window 3904 32=true := by decide +kernel
private theorem p3936 : window 3936 32=true := by decide +kernel
private theorem p3968 : window 3968 32=true := by decide +kernel
private theorem p4000 : window 4000 32=true := by decide +kernel
private theorem p4032 : window 4032 32=true := by decide +kernel
private theorem p4064 : window 4064 32=true := by decide +kernel
theorem priceRange2048 (i : ℕ) (low : 2048 ≤ i) (high : i < 4096) : checked i=true := by
  by_cases h3072 : i < 3072
  · by_cases h2560 : i < 2560
    · by_cases h2304 : i < 2304
      · by_cases h2176 : i < 2176
        · by_cases h2112 : i < 2112
          · by_cases h2080 : i < 2080
            · exact in_window p2048 (by omega) (by omega)
            · exact in_window p2080 (by omega) (by omega)
          · by_cases h2144 : i < 2144
            · exact in_window p2112 (by omega) (by omega)
            · exact in_window p2144 (by omega) (by omega)
        · by_cases h2240 : i < 2240
          · by_cases h2208 : i < 2208
            · exact in_window p2176 (by omega) (by omega)
            · exact in_window p2208 (by omega) (by omega)
          · by_cases h2272 : i < 2272
            · exact in_window p2240 (by omega) (by omega)
            · exact in_window p2272 (by omega) (by omega)
      · by_cases h2432 : i < 2432
        · by_cases h2368 : i < 2368
          · by_cases h2336 : i < 2336
            · exact in_window p2304 (by omega) (by omega)
            · exact in_window p2336 (by omega) (by omega)
          · by_cases h2400 : i < 2400
            · exact in_window p2368 (by omega) (by omega)
            · exact in_window p2400 (by omega) (by omega)
        · by_cases h2496 : i < 2496
          · by_cases h2464 : i < 2464
            · exact in_window p2432 (by omega) (by omega)
            · exact in_window p2464 (by omega) (by omega)
          · by_cases h2528 : i < 2528
            · exact in_window p2496 (by omega) (by omega)
            · exact in_window p2528 (by omega) (by omega)
    · by_cases h2816 : i < 2816
      · by_cases h2688 : i < 2688
        · by_cases h2624 : i < 2624
          · by_cases h2592 : i < 2592
            · exact in_window p2560 (by omega) (by omega)
            · exact in_window p2592 (by omega) (by omega)
          · by_cases h2656 : i < 2656
            · exact in_window p2624 (by omega) (by omega)
            · exact in_window p2656 (by omega) (by omega)
        · by_cases h2752 : i < 2752
          · by_cases h2720 : i < 2720
            · exact in_window p2688 (by omega) (by omega)
            · exact in_window p2720 (by omega) (by omega)
          · by_cases h2784 : i < 2784
            · exact in_window p2752 (by omega) (by omega)
            · exact in_window p2784 (by omega) (by omega)
      · by_cases h2944 : i < 2944
        · by_cases h2880 : i < 2880
          · by_cases h2848 : i < 2848
            · exact in_window p2816 (by omega) (by omega)
            · exact in_window p2848 (by omega) (by omega)
          · by_cases h2912 : i < 2912
            · exact in_window p2880 (by omega) (by omega)
            · exact in_window p2912 (by omega) (by omega)
        · by_cases h3008 : i < 3008
          · by_cases h2976 : i < 2976
            · exact in_window p2944 (by omega) (by omega)
            · exact in_window p2976 (by omega) (by omega)
          · by_cases h3040 : i < 3040
            · exact in_window p3008 (by omega) (by omega)
            · exact in_window p3040 (by omega) (by omega)
  · by_cases h3584 : i < 3584
    · by_cases h3328 : i < 3328
      · by_cases h3200 : i < 3200
        · by_cases h3136 : i < 3136
          · by_cases h3104 : i < 3104
            · exact in_window p3072 (by omega) (by omega)
            · exact in_window p3104 (by omega) (by omega)
          · by_cases h3168 : i < 3168
            · exact in_window p3136 (by omega) (by omega)
            · exact in_window p3168 (by omega) (by omega)
        · by_cases h3264 : i < 3264
          · by_cases h3232 : i < 3232
            · exact in_window p3200 (by omega) (by omega)
            · exact in_window p3232 (by omega) (by omega)
          · by_cases h3296 : i < 3296
            · exact in_window p3264 (by omega) (by omega)
            · exact in_window p3296 (by omega) (by omega)
      · by_cases h3456 : i < 3456
        · by_cases h3392 : i < 3392
          · by_cases h3360 : i < 3360
            · exact in_window p3328 (by omega) (by omega)
            · exact in_window p3360 (by omega) (by omega)
          · by_cases h3424 : i < 3424
            · exact in_window p3392 (by omega) (by omega)
            · exact in_window p3424 (by omega) (by omega)
        · by_cases h3520 : i < 3520
          · by_cases h3488 : i < 3488
            · exact in_window p3456 (by omega) (by omega)
            · exact in_window p3488 (by omega) (by omega)
          · by_cases h3552 : i < 3552
            · exact in_window p3520 (by omega) (by omega)
            · exact in_window p3552 (by omega) (by omega)
    · by_cases h3840 : i < 3840
      · by_cases h3712 : i < 3712
        · by_cases h3648 : i < 3648
          · by_cases h3616 : i < 3616
            · exact in_window p3584 (by omega) (by omega)
            · exact in_window p3616 (by omega) (by omega)
          · by_cases h3680 : i < 3680
            · exact in_window p3648 (by omega) (by omega)
            · exact in_window p3680 (by omega) (by omega)
        · by_cases h3776 : i < 3776
          · by_cases h3744 : i < 3744
            · exact in_window p3712 (by omega) (by omega)
            · exact in_window p3744 (by omega) (by omega)
          · by_cases h3808 : i < 3808
            · exact in_window p3776 (by omega) (by omega)
            · exact in_window p3808 (by omega) (by omega)
      · by_cases h3968 : i < 3968
        · by_cases h3904 : i < 3904
          · by_cases h3872 : i < 3872
            · exact in_window p3840 (by omega) (by omega)
            · exact in_window p3872 (by omega) (by omega)
          · by_cases h3936 : i < 3936
            · exact in_window p3904 (by omega) (by omega)
            · exact in_window p3936 (by omega) (by omega)
        · by_cases h4032 : i < 4032
          · by_cases h4000 : i < 4000
            · exact in_window p3968 (by omega) (by omega)
            · exact in_window p4000 (by omega) (by omega)
          · by_cases h4064 : i < 4064
            · exact in_window p4032 (by omega) (by omega)
            · exact in_window p4064 (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices
