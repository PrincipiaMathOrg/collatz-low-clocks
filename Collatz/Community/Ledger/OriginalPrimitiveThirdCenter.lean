import Collatz.Community.Ledger.OriginalSeedClearanceTree
import Collatz.Community.Ledger.OriginalTransientShortPath

/-!
# The third primitive contact center and its exact affordable excursion bound

For the center `2625621430780`, the largest affordable seed is `15023849`.
The largest ordinary shortcut iterate of all seeds through this cutoff is
`30171305459816`, attained at clock 92 from `6631675`. One step from the
upper center already exceeds this maximum, which excludes an arrival at
the upper center at every independent clock.
-/
namespace CollatzConjecture.OriginalPrimitiveThirdCenter

open Function
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

abbrev center : ℕ := 2625621430780
abbrev upperCenter : ℕ := 23630592877019

private abbrev tree := OriginalSeedClearanceTree.tree 15023849 30171305459817 263
open OriginalSeedClearanceTree (fork)

private theorem part_27 : tree 12 27 4096 137 19683=true := by decide +kernel
private theorem part_2075 : tree 12 2075 4096 3326 6561=true := by decide +kernel
private theorem part_1051 : tree 12 1051 4096 15173 59049=true := by decide +kernel
private theorem part_3099 : tree 12 3099 4096 14899 19683=true := by decide +kernel
private theorem part_539 : tree 12 539 4096 866 6561=true := by decide +kernel
private theorem part_1563 : tree 12 1563 4096 2506 6561=true := by decide +kernel
private theorem part_3611 : tree 12 3611 4096 17360 19683=true := by decide +kernel
private theorem part_283 : tree 12 283 4096 1367 19683=true := by decide +kernel
private theorem part_2331 : tree 12 2331 4096 3736 6561=true := by decide +kernel
private theorem part_1307 : tree 12 1307 4096 18863 59049=true := by decide +kernel
private theorem part_3355 : tree 12 3355 4096 16129 19683=true := by decide +kernel
private theorem part_795 : tree 12 795 4096 3827 19683=true := by decide +kernel
private theorem part_2843 : tree 12 2843 4096 41006 59049=true := by decide +kernel
private theorem part_1819 : tree 12 1819 4096 78731 177147=true := by decide +kernel
private theorem part_3867 : tree 12 3867 4096 55768 59049=true := by decide +kernel
private theorem part_155 : tree 12 155 4096 251 6561=true := by decide +kernel
private theorem part_1179 : tree 12 1179 4096 1891 6561=true := by decide +kernel
private theorem part_3227 : tree 12 3227 4096 15515 19683=true := by decide +kernel
private theorem part_667 : tree 12 667 4096 9638 59049=true := by decide +kernel
private theorem part_2715 : tree 12 2715 4096 13054 19683=true := by decide +kernel
private theorem part_1691 : tree 12 1691 4096 2711 6561=true := by decide +kernel
private theorem part_3739 : tree 12 3739 4096 17975 19683=true := by decide +kernel
private theorem part_411 : tree 12 411 4096 661 6561=true := by decide +kernel
private theorem part_2459 : tree 12 2459 4096 11825 19683=true := by decide +kernel
private theorem part_3483 : tree 12 3483 4096 5582 6561=true := by decide +kernel
private theorem part_91 : tree 12 91 4096 445 19683=true := by decide +kernel
private theorem part_2139 : tree 12 2139 4096 30860 59049=true := by decide +kernel
private theorem part_1115 : tree 12 1115 4096 5366 19683=true := by decide +kernel
private theorem part_3163 : tree 12 3163 4096 5069 6561=true := by decide +kernel
private theorem part_603 : tree 12 603 4096 2906 19683=true := by decide +kernel
private theorem part_2651 : tree 12 2651 4096 4249 6561=true := by decide +kernel
private theorem part_1627 : tree 12 1627 4096 2609 6561=true := by decide +kernel
private theorem part_859 : tree 12 859 4096 1379 6561=true := by decide +kernel
private theorem part_1883 : tree 12 1883 4096 3019 6561=true := by decide +kernel
private theorem part_3931 : tree 12 3931 4096 18899 19683=true := by decide +kernel
private theorem part_251 : tree 12 251 4096 3644 59049=true := by decide +kernel
private theorem part_2299 : tree 12 2299 4096 11056 19683=true := by decide +kernel
private theorem part_1275 : tree 12 1275 4096 2045 6561=true := by decide +kernel
private theorem part_3323 : tree 12 3323 4096 15977 19683=true := by decide +kernel
private theorem part_763 : tree 12 763 4096 1225 6561=true := by decide +kernel
private theorem part_2811 : tree 12 2811 4096 13517 19683=true := by decide +kernel
private theorem part_3835 : tree 12 3835 4096 6146 6561=true := by decide +kernel
private theorem part_3067 : tree 12 3067 4096 4916 6561=true := by decide +kernel
private theorem part_2043 : tree 12 2043 4096 9827 19683=true := by decide +kernel
private theorem part_4091 : tree 12 4091 4096 6556 6561=true := by decide +kernel
private theorem part_71 : tree 12 71 4096 350 19683=true := by decide +kernel
private theorem part_2119 : tree 12 2119 4096 3397 6561=true := by decide +kernel
private theorem part_1095 : tree 12 1095 4096 1757 6561=true := by decide +kernel
private theorem part_327 : tree 12 327 4096 1579 19683=true := by decide +kernel
private theorem part_2375 : tree 12 2375 4096 34262 59049=true := by decide +kernel
private theorem part_1351 : tree 12 1351 4096 6500 19683=true := by decide +kernel
private theorem part_3399 : tree 12 3399 4096 5447 6561=true := by decide +kernel
private theorem part_839 : tree 12 839 4096 4040 19683=true := by decide +kernel
private theorem part_2887 : tree 12 2887 4096 4627 6561=true := by decide +kernel
private theorem part_1863 : tree 12 1863 4096 2987 6561=true := by decide +kernel
private theorem part_167 : tree 12 167 4096 2429 59049=true := by decide +kernel
private theorem part_2215 : tree 12 2215 4096 10651 19683=true := by decide +kernel
private theorem part_1191 : tree 12 1191 4096 1910 6561=true := by decide +kernel
private theorem part_3239 : tree 12 3239 4096 15572 19683=true := by decide +kernel
private theorem part_679 : tree 12 679 4096 1090 6561=true := by decide +kernel
private theorem part_2727 : tree 12 2727 4096 13112 19683=true := by decide +kernel
private theorem part_3751 : tree 12 3751 4096 6011 6561=true := by decide +kernel
private theorem part_2983 : tree 12 2983 4096 4781 6561=true := by decide +kernel
private theorem part_1959 : tree 12 1959 4096 9422 19683=true := by decide +kernel
private theorem part_4007 : tree 12 4007 4096 6421 6561=true := by decide +kernel
private theorem part_103 : tree 12 103 4096 167 6561=true := by decide +kernel
private theorem part_2151 : tree 12 2151 4096 10343 19683=true := by decide +kernel
private theorem part_1127 : tree 12 1127 4096 5422 19683=true := by decide +kernel
private theorem part_3175 : tree 12 3175 4096 45791 59049=true := by decide +kernel
private theorem part_2663 : tree 12 2663 4096 4268 6561=true := by decide +kernel
private theorem part_1639 : tree 12 1639 4096 7883 19683=true := by decide +kernel
private theorem part_3687 : tree 12 3687 4096 5908 6561=true := by decide +kernel
private theorem part_359 : tree 12 359 4096 577 6561=true := by decide +kernel
private theorem part_2407 : tree 12 2407 4096 11573 19683=true := by decide +kernel
private theorem part_1383 : tree 12 1383 4096 6652 19683=true := by decide +kernel
private theorem part_3431 : tree 12 3431 4096 49481 59049=true := by decide +kernel
private theorem part_871 : tree 12 871 4096 12575 59049=true := by decide +kernel
private theorem part_2919 : tree 12 2919 4096 14033 19683=true := by decide +kernel
private theorem part_1895 : tree 12 1895 4096 27337 59049=true := by decide +kernel
private theorem part_3943 : tree 12 3943 4096 170585 177147=true := by decide +kernel
private theorem part_2279 : tree 12 2279 4096 3653 6561=true := by decide +kernel
private theorem part_1255 : tree 12 1255 4096 6038 19683=true := by decide +kernel
private theorem part_3303 : tree 12 3303 4096 5293 6561=true := by decide +kernel
private theorem part_743 : tree 12 743 4096 3577 19683=true := by decide +kernel
private theorem part_2791 : tree 12 2791 4096 40256 59049=true := by decide +kernel
private theorem part_1767 : tree 12 1767 4096 8498 19683=true := by decide +kernel
private theorem part_3815 : tree 12 3815 4096 6113 6561=true := by decide +kernel
private theorem part_487 : tree 12 487 4096 2348 19683=true := by decide +kernel
private theorem part_2535 : tree 12 2535 4096 4063 6561=true := by decide +kernel
private theorem part_1511 : tree 12 1511 4096 2423 6561=true := by decide +kernel
private theorem part_207 : tree 12 207 4096 334 6561=true := by decide +kernel
private theorem part_2255 : tree 12 2255 4096 10844 19683=true := by decide +kernel
private theorem part_3279 : tree 12 3279 4096 5255 6561=true := by decide +kernel
private theorem part_719 : tree 12 719 4096 1154 6561=true := by decide +kernel
private theorem part_2767 : tree 12 2767 4096 13304 19683=true := by decide +kernel
private theorem part_1743 : tree 12 1743 4096 8383 19683=true := by decide +kernel
private theorem part_3791 : tree 12 3791 4096 54674 59049=true := by decide +kernel
private theorem part_2511 : tree 12 2511 4096 4025 6561=true := by decide +kernel
private theorem part_1487 : tree 12 1487 4096 7154 19683=true := by decide +kernel
private theorem part_3535 : tree 12 3535 4096 5665 6561=true := by decide +kernel
private theorem part_47 : tree 12 47 4096 233 19683=true := by decide +kernel
private theorem part_2095 : tree 12 2095 4096 3358 6561=true := by decide +kernel
private theorem part_1071 : tree 12 1071 4096 1718 6561=true := by decide +kernel
private theorem part_559 : tree 12 559 4096 2693 19683=true := by decide +kernel
private theorem part_2607 : tree 12 2607 4096 4178 6561=true := by decide +kernel
private theorem part_1583 : tree 12 1583 4096 22841 59049=true := by decide +kernel
private theorem part_3631 : tree 12 3631 4096 17455 19683=true := by decide +kernel
private theorem part_303 : tree 12 303 4096 488 6561=true := by decide +kernel
private theorem part_1327 : tree 12 1327 4096 2128 6561=true := by decide +kernel
private theorem part_3375 : tree 12 3375 4096 16226 19683=true := by decide +kernel
private theorem part_111 : tree 12 111 4096 1619 59049=true := by decide +kernel
private theorem part_2159 : tree 12 2159 4096 10381 19683=true := by decide +kernel
private theorem part_1135 : tree 12 1135 4096 1820 6561=true := by decide +kernel
private theorem part_3183 : tree 12 3183 4096 15302 19683=true := by decide +kernel
private theorem part_623 : tree 12 623 4096 1000 6561=true := by decide +kernel
private theorem part_2671 : tree 12 2671 4096 12842 19683=true := by decide +kernel
private theorem part_3695 : tree 12 3695 4096 5921 6561=true := by decide +kernel
private theorem part_2927 : tree 12 2927 4096 4691 6561=true := by decide +kernel
private theorem part_1903 : tree 12 1903 4096 9152 19683=true := by decide +kernel
private theorem part_3951 : tree 12 3951 4096 6331 6561=true := by decide +kernel
private theorem part_239 : tree 12 239 4096 1154 19683=true := by decide +kernel
private theorem part_2287 : tree 12 2287 4096 32987 59049=true := by decide +kernel
private theorem part_1263 : tree 12 1263 4096 54674 177147=true := by decide +kernel
private theorem part_3311 : tree 12 3311 4096 47749 59049=true := by decide +kernel
private theorem part_751 : tree 12 751 4096 10844 59049=true := by decide +kernel
private theorem part_2799 : tree 12 2799 4096 13456 19683=true := by decide +kernel
private theorem part_1775 : tree 12 1775 4096 2845 6561=true := by decide +kernel
private theorem part_3823 : tree 12 3823 4096 18377 19683=true := by decide +kernel
private theorem part_495 : tree 12 495 4096 7154 59049=true := by decide +kernel
private theorem part_2543 : tree 12 2543 4096 12226 19683=true := by decide +kernel
private theorem part_1519 : tree 12 1519 4096 2435 6561=true := by decide +kernel
private theorem part_3567 : tree 12 3567 4096 17147 19683=true := by decide +kernel
private theorem part_1007 : tree 12 1007 4096 1615 6561=true := by decide +kernel
private theorem part_3055 : tree 12 3055 4096 14687 19683=true := by decide +kernel
private theorem part_4079 : tree 12 4079 4096 6536 6561=true := by decide +kernel
private theorem part_31 : tree 12 31 4096 155 19683=true := by decide +kernel
private theorem part_2079 : tree 12 2079 4096 3332 6561=true := by decide +kernel
private theorem part_1055 : tree 12 1055 4096 15227 59049=true := by decide +kernel
private theorem part_3103 : tree 12 3103 4096 14917 19683=true := by decide +kernel
private theorem part_543 : tree 12 543 4096 872 6561=true := by decide +kernel
private theorem part_1567 : tree 12 1567 4096 2512 6561=true := by decide +kernel
private theorem part_3615 : tree 12 3615 4096 17378 19683=true := by decide +kernel
private theorem part_799 : tree 12 799 4096 1282 6561=true := by decide +kernel
private theorem part_2847 : tree 12 2847 4096 13688 19683=true := by decide +kernel
private theorem part_3871 : tree 12 3871 4096 6203 6561=true := by decide +kernel
private theorem part_159 : tree 12 159 4096 2308 59049=true := by decide +kernel
private theorem part_2207 : tree 12 2207 4096 95498 177147=true := by decide +kernel
private theorem part_1183 : tree 12 1183 4096 5690 19683=true := by decide +kernel
private theorem part_3231 : tree 12 3231 4096 46595 59049=true := by decide +kernel
private theorem part_671 : tree 12 671 4096 3230 19683=true := by decide +kernel
private theorem part_2719 : tree 12 2719 4096 4357 6561=true := by decide +kernel
private theorem part_1695 : tree 12 1695 4096 24452 59049=true := by decide +kernel
private theorem part_3743 : tree 12 3743 4096 17992 19683=true := by decide +kernel
private theorem part_415 : tree 12 415 4096 2000 19683=true := by decide +kernel
private theorem part_2463 : tree 12 2463 4096 3947 6561=true := by decide +kernel
private theorem part_1439 : tree 12 1439 4096 20762 59049=true := by decide +kernel
private theorem part_3487 : tree 12 3487 4096 16762 19683=true := by decide +kernel
private theorem part_927 : tree 12 927 4096 1487 6561=true := by decide +kernel
private theorem part_1951 : tree 12 1951 4096 3127 6561=true := by decide +kernel
private theorem part_3999 : tree 12 3999 4096 19223 19683=true := by decide +kernel
private theorem part_223 : tree 12 223 4096 1079 19683=true := by decide +kernel
private theorem part_2271 : tree 12 2271 4096 3640 6561=true := by decide +kernel
private theorem part_1247 : tree 12 1247 4096 2000 6561=true := by decide +kernel
private theorem part_479 : tree 12 479 4096 2308 19683=true := by decide +kernel
private theorem part_2527 : tree 12 2527 4096 36449 59049=true := by decide +kernel
private theorem part_1503 : tree 12 1503 4096 7229 19683=true := by decide +kernel
private theorem part_3551 : tree 12 3551 4096 5690 6561=true := by decide +kernel
private theorem part_991 : tree 12 991 4096 4769 19683=true := by decide +kernel
private theorem part_3039 : tree 12 3039 4096 4870 6561=true := by decide +kernel
private theorem part_2015 : tree 12 2015 4096 3230 6561=true := by decide +kernel
private theorem part_63 : tree 12 63 4096 103 6561=true := by decide +kernel
private theorem part_2111 : tree 12 2111 4096 10151 19683=true := by decide +kernel
private theorem part_3135 : tree 12 3135 4096 5024 6561=true := by decide +kernel
private theorem part_319 : tree 12 319 4096 4616 59049=true := by decide +kernel
private theorem part_2367 : tree 12 2367 4096 11380 19683=true := by decide +kernel
private theorem part_1343 : tree 12 1343 4096 2153 6561=true := by decide +kernel
private theorem part_3391 : tree 12 3391 4096 16301 19683=true := by decide +kernel
private theorem part_831 : tree 12 831 4096 1333 6561=true := by decide +kernel
private theorem part_2879 : tree 12 2879 4096 13841 19683=true := by decide +kernel
private theorem part_3903 : tree 12 3903 4096 6254 6561=true := by decide +kernel
private theorem part_191 : tree 12 191 4096 308 6561=true := by decide +kernel
private theorem part_1215 : tree 12 1215 4096 1948 6561=true := by decide +kernel
private theorem part_3263 : tree 12 3263 4096 15686 19683=true := by decide +kernel
private theorem part_703 : tree 12 703 4096 10151 59049=true := by decide +kernel
private theorem part_2751 : tree 12 2751 4096 13225 19683=true := by decide +kernel
private theorem part_1727 : tree 12 1727 4096 2768 6561=true := by decide +kernel
private theorem part_3775 : tree 12 3775 4096 18146 19683=true := by decide +kernel
private theorem part_447 : tree 12 447 4096 2153 19683=true := by decide +kernel
private theorem part_2495 : tree 12 2495 4096 35984 59049=true := by decide +kernel
private theorem part_1471 : tree 12 1471 4096 63665 177147=true := by decide +kernel
private theorem part_3519 : tree 12 3519 4096 50746 59049=true := by decide +kernel
private theorem part_959 : tree 12 959 4096 13841 59049=true := by decide +kernel
private theorem part_3007 : tree 12 3007 4096 14455 19683=true := by decide +kernel
private theorem part_1983 : tree 12 1983 4096 3178 6561=true := by decide +kernel
private theorem part_4031 : tree 12 4031 4096 19376 19683=true := by decide +kernel
private theorem part_127 : tree 12 127 4096 205 6561=true := by decide +kernel
private theorem part_2175 : tree 12 2175 4096 10457 19683=true := by decide +kernel
private theorem part_1151 : tree 12 1151 4096 5536 19683=true := by decide +kernel
private theorem part_3199 : tree 12 3199 4096 46133 59049=true := by decide +kernel
private theorem part_639 : tree 12 639 4096 9227 59049=true := by decide +kernel
private theorem part_2687 : tree 12 2687 4096 12917 19683=true := by decide +kernel
private theorem part_1663 : tree 12 1663 4096 23989 59049=true := by decide +kernel
private theorem part_3711 : tree 12 3711 4096 160541 177147=true := by decide +kernel
private theorem part_2431 : tree 12 2431 4096 3896 6561=true := by decide +kernel
private theorem part_1407 : tree 12 1407 4096 6767 19683=true := by decide +kernel
private theorem part_3455 : tree 12 3455 4096 5536 6561=true := by decide +kernel
private theorem part_895 : tree 12 895 4096 4306 19683=true := by decide +kernel
private theorem part_2943 : tree 12 2943 4096 42443 59049=true := by decide +kernel
private theorem part_1919 : tree 12 1919 4096 9227 19683=true := by decide +kernel
private theorem part_3967 : tree 12 3967 4096 6356 6561=true := by decide +kernel
private theorem part_255 : tree 12 255 4096 410 6561=true := by decide +kernel
private theorem part_2303 : tree 12 2303 4096 11072 19683=true := by decide +kernel
private theorem part_1279 : tree 12 1279 4096 6151 19683=true := by decide +kernel
private theorem part_3327 : tree 12 3327 4096 47978 59049=true := by decide +kernel
private theorem part_767 : tree 12 767 4096 11072 59049=true := by decide +kernel
private theorem part_2815 : tree 12 2815 4096 13532 19683=true := by decide +kernel
private theorem part_1791 : tree 12 1791 4096 25834 59049=true := by decide +kernel
private theorem part_3839 : tree 12 3839 4096 166076 177147=true := by decide +kernel
private theorem part_511 : tree 12 511 4096 7381 59049=true := by decide +kernel
private theorem part_2559 : tree 12 2559 4096 110717 177147=true := by decide +kernel
private theorem part_1535 : tree 12 1535 4096 7381 19683=true := by decide +kernel
private theorem part_3583 : tree 12 3583 4096 51668 59049=true := by decide +kernel
private theorem part_1023 : tree 12 1023 4096 14762 59049=true := by decide +kernel
private theorem part_3071 : tree 12 3071 4096 132860 177147=true := by decide +kernel
private theorem part_2047 : tree 12 2047 4096 88573 177147=true := by decide +kernel
private theorem part_4095 : tree 12 4095 4096 531440 531441=true := by decide +kernel

private theorem certificate : tree 24 0 1 0 1=true :=
  (fork (by decide +kernel)
    (by decide +kernel)
    (fork (by decide +kernel)
      (by decide +kernel)
      (fork (by decide +kernel)
        (fork (by decide +kernel)
          (by decide +kernel)
          (fork (by decide +kernel)
            (by decide +kernel)
            (fork (by decide +kernel)
              (fork (by decide +kernel)
                (fork (by decide +kernel)
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_27 part_2075)
                        (fork (by decide +kernel) part_1051 part_3099))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_539 (by decide +kernel))
                        (fork (by decide +kernel) part_1563 part_3611)))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_283 part_2331)
                        (fork (by decide +kernel) part_1307 part_3355))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_795 part_2843)
                        (fork (by decide +kernel) part_1819 part_3867))))
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_155 (by decide +kernel))
                        (fork (by decide +kernel) part_1179 part_3227))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_667 part_2715)
                        (fork (by decide +kernel) part_1691 part_3739)))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_411 part_2459)
                        (fork (by decide +kernel) (by decide +kernel) part_3483))
                      (by decide +kernel))))
                (fork (by decide +kernel)
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_91 part_2139)
                        (fork (by decide +kernel) part_1115 part_3163))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_603 part_2651)
                        (fork (by decide +kernel) part_1627 (by decide +kernel))))
                    (fork (by decide +kernel)
                      (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_859 (by decide +kernel))
                        (fork (by decide +kernel) part_1883 part_3931))))
                  (by decide +kernel)))
              (fork (by decide +kernel)
                (by decide +kernel)
                (fork (by decide +kernel)
                  (by decide +kernel)
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_251 part_2299)
                        (fork (by decide +kernel) part_1275 part_3323))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_763 part_2811)
                        (fork (by decide +kernel) (by decide +kernel) part_3835)))
                    (fork (by decide +kernel)
                      (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) (by decide +kernel) part_3067)
                        (fork (by decide +kernel) part_2043 part_4091)))))))))
        (fork (by decide +kernel)
          (fork (by decide +kernel)
            (fork (by decide +kernel)
              (fork (by decide +kernel)
                (by decide +kernel)
                (fork (by decide +kernel)
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_71 part_2119)
                        (fork (by decide +kernel) part_1095 (by decide +kernel)))
                      (by decide +kernel))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_327 part_2375)
                        (fork (by decide +kernel) part_1351 part_3399))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_839 part_2887)
                        (fork (by decide +kernel) part_1863 (by decide +kernel)))))
                  (by decide +kernel)))
              (fork (by decide +kernel)
                (fork (by decide +kernel)
                  (by decide +kernel)
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_167 part_2215)
                        (fork (by decide +kernel) part_1191 part_3239))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_679 part_2727)
                        (fork (by decide +kernel) (by decide +kernel) part_3751)))
                    (fork (by decide +kernel)
                      (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) (by decide +kernel) part_2983)
                        (fork (by decide +kernel) part_1959 part_4007)))))
                (fork (by decide +kernel)
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_103 part_2151)
                        (fork (by decide +kernel) part_1127 part_3175))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) (by decide +kernel) part_2663)
                        (fork (by decide +kernel) part_1639 part_3687)))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_359 part_2407)
                        (fork (by decide +kernel) part_1383 part_3431))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_871 part_2919)
                        (fork (by decide +kernel) part_1895 part_3943))))
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) (by decide +kernel) part_2279)
                        (fork (by decide +kernel) part_1255 part_3303))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_743 part_2791)
                        (fork (by decide +kernel) part_1767 part_3815)))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_487 part_2535)
                        (fork (by decide +kernel) part_1511 (by decide +kernel)))
                      (by decide +kernel))))))
            (by decide +kernel))
          (fork (by decide +kernel)
            (fork (by decide +kernel)
              (fork (by decide +kernel)
                (by decide +kernel)
                (fork (by decide +kernel)
                  (by decide +kernel)
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_207 part_2255)
                        (fork (by decide +kernel) (by decide +kernel) part_3279))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_719 part_2767)
                        (fork (by decide +kernel) part_1743 part_3791)))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) (by decide +kernel) part_2511)
                        (fork (by decide +kernel) part_1487 part_3535))
                      (by decide +kernel)))))
              (fork (by decide +kernel)
                (fork (by decide +kernel)
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_47 part_2095)
                        (fork (by decide +kernel) part_1071 (by decide +kernel)))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_559 part_2607)
                        (fork (by decide +kernel) part_1583 part_3631)))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_303 (by decide +kernel))
                        (fork (by decide +kernel) part_1327 part_3375))
                      (by decide +kernel)))
                  (by decide +kernel))
                (fork (by decide +kernel)
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_111 part_2159)
                        (fork (by decide +kernel) part_1135 part_3183))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_623 part_2671)
                        (fork (by decide +kernel) (by decide +kernel) part_3695)))
                    (fork (by decide +kernel)
                      (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) (by decide +kernel) part_2927)
                        (fork (by decide +kernel) part_1903 part_3951))))
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_239 part_2287)
                        (fork (by decide +kernel) part_1263 part_3311))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_751 part_2799)
                        (fork (by decide +kernel) part_1775 part_3823)))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_495 part_2543)
                        (fork (by decide +kernel) part_1519 part_3567))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_1007 part_3055)
                        (fork (by decide +kernel) (by decide +kernel) part_4079)))))))
            (fork (by decide +kernel)
              (fork (by decide +kernel)
                (fork (by decide +kernel)
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_31 part_2079)
                        (fork (by decide +kernel) part_1055 part_3103))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_543 (by decide +kernel))
                        (fork (by decide +kernel) part_1567 part_3615)))
                    (fork (by decide +kernel)
                      (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_799 part_2847)
                        (fork (by decide +kernel) (by decide +kernel) part_3871))))
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_159 part_2207)
                        (fork (by decide +kernel) part_1183 part_3231))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_671 part_2719)
                        (fork (by decide +kernel) part_1695 part_3743)))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_415 part_2463)
                        (fork (by decide +kernel) part_1439 part_3487))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_927 (by decide +kernel))
                        (fork (by decide +kernel) part_1951 part_3999)))))
                (fork (by decide +kernel)
                  (by decide +kernel)
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_223 part_2271)
                        (fork (by decide +kernel) part_1247 (by decide +kernel)))
                      (by decide +kernel))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_479 part_2527)
                        (fork (by decide +kernel) part_1503 part_3551))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_991 part_3039)
                        (fork (by decide +kernel) part_2015 (by decide +kernel)))))))
              (fork (by decide +kernel)
                (fork (by decide +kernel)
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_63 part_2111)
                        (fork (by decide +kernel) (by decide +kernel) part_3135))
                      (by decide +kernel))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_319 part_2367)
                        (fork (by decide +kernel) part_1343 part_3391))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_831 part_2879)
                        (fork (by decide +kernel) (by decide +kernel) part_3903))))
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_191 (by decide +kernel))
                        (fork (by decide +kernel) part_1215 part_3263))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_703 part_2751)
                        (fork (by decide +kernel) part_1727 part_3775)))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_447 part_2495)
                        (fork (by decide +kernel) part_1471 part_3519))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_959 part_3007)
                        (fork (by decide +kernel) part_1983 part_4031)))))
                (fork (by decide +kernel)
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_127 part_2175)
                        (fork (by decide +kernel) part_1151 part_3199))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_639 part_2687)
                        (fork (by decide +kernel) part_1663 part_3711)))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) (by decide +kernel) part_2431)
                        (fork (by decide +kernel) part_1407 part_3455))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_895 part_2943)
                        (fork (by decide +kernel) part_1919 part_3967))))
                  (fork (by decide +kernel)
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_255 part_2303)
                        (fork (by decide +kernel) part_1279 part_3327))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_767 part_2815)
                        (fork (by decide +kernel) part_1791 part_3839)))
                    (fork (by decide +kernel)
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_511 part_2559)
                        (fork (by decide +kernel) part_1535 part_3583))
                      (fork (by decide +kernel)
                        (fork (by decide +kernel) part_1023 part_3071)
                        (fork (by decide +kernel) part_2047 part_4095))))))))))))

/-- A strong-induction certificate for every individual forward clock. -/
theorem bounded {z : ℕ} (small : z≤15023849) (j : ℕ) :
    T^[j] z ≤ 30171305459816 :=
  Nat.le_of_lt_succ (OriginalSeedClearanceTree.bounded (by decide) certificate small j)

/-- The bound is attained by a seed in the interval. -/
theorem attained : T^[92] 6631675 = 30171305459816 := by decide +kernel

theorem address : 9*center-1=upperCenter ∧ upperCenter/(8*196609)=15023849 ∧
    T upperCenter=35445889315529 := by decide +kernel

/-- Every positive seed admitted by the original center price misses the upper. -/
theorem seed_free : OriginalTransientShortPath.SeedFree (9*center-1) := by
  intro z j _ fee meet
  have small : z≤15023849 := by change 8*196609*z≤23630592877019 at fee; omega
  have max := bounded small (j+1)
  rw [iterate_succ_apply',meet,address.1,address.2.2] at max
  omega

/-- Ordinary transience of the physical upper center at all positive clocks. -/
theorem transient : OriginalTransientShortPath.Transient (9*center-1) := by
  apply OriginalTransientShortPath.transient_of_reaches_one (j := 246) (by decide)
  decide +kernel

#print axioms bounded
#print axioms attained
#print axioms seed_free
#print axioms transient
end CollatzConjecture.OriginalPrimitiveThirdCenter
