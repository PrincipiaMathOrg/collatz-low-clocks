import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants23
import Collatz.Community.Ledger.Row314Exact62Grants24
import Collatz.Community.Ledger.Row314Exact62Grants25
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_16_6561 (k : ℕ) : Options (16+6561*k) := @directAt 16 6561 16 6561 coupon951 0 1 rfl rfl k

theorem cell_2203_6561 (k : ℕ) : Options (2203+6561*k) := @directAt 2203 6561 2203 6561 coupon952 0 1 rfl rfl k

theorem cell_4390_6561 (k : ℕ) : Options (4390+6561*k) := @directAt 4390 6561 4390 6561 coupon953 0 1 rfl rfl k

theorem cell_16_2187 : ∀ k, Options (16+2187*k) :=
  split (r:=16) (m:=2187) cell_16_6561 cell_2203_6561 cell_4390_6561

theorem cell_745_2187 (k : ℕ) : Options (745+2187*k) := @directAt 745 2187 745 2187 coupon954 0 1 rfl rfl k

theorem cell_1474_2187 (k : ℕ) : Options (1474+2187*k) := @directAt 1474 2187 1474 2187 coupon955 0 1 rfl rfl k

theorem cell_16_729 : ∀ k, Options (16+729*k) :=
  split (r:=16) (m:=729) cell_16_2187 cell_745_2187 cell_1474_2187

theorem cell_259_2187 (k : ℕ) : Options (259+2187*k) := @directAt 259 2187 259 2187 coupon956 0 1 rfl rfl k

theorem cell_988_2187 (k : ℕ) : Options (988+2187*k) := @directAt 988 2187 988 2187 coupon957 0 1 rfl rfl k

theorem cell_1717_6561 (k : ℕ) : Options (1717+6561*k) := @directAt 1717 6561 1717 6561 coupon958 0 1 rfl rfl k

theorem cell_3904_6561 (k : ℕ) : Options (3904+6561*k) := @directAt 3904 6561 3904 6561 coupon959 0 1 rfl rfl k

theorem cell_6091_6561 (k : ℕ) : Options (6091+6561*k) := @directAt 6091 6561 6091 6561 coupon960 0 1 rfl rfl k

theorem cell_1717_2187 : ∀ k, Options (1717+2187*k) :=
  split (r:=1717) (m:=2187) cell_1717_6561 cell_3904_6561 cell_6091_6561

theorem cell_259_729 : ∀ k, Options (259+729*k) :=
  split (r:=259) (m:=729) cell_259_2187 cell_988_2187 cell_1717_2187

theorem cell_502_2187 (k : ℕ) : Options (502+2187*k) := @directAt 502 2187 502 2187 coupon961 0 1 rfl rfl k

theorem cell_1231_2187 (k : ℕ) : Options (1231+2187*k) := @directAt 1231 2187 1231 2187 coupon962 0 1 rfl rfl k

theorem cell_1960_6561 (k : ℕ) : Options (1960+6561*k) := @directAt 1960 6561 1960 6561 coupon964 0 1 rfl rfl k

theorem cell_4147_6561 (k : ℕ) : Options (4147+6561*k) := @signedAt 4147 6561 1960 2187 4147 6561 coupon963 coupon965 1 3 0 1 rfl rfl rfl rfl k

theorem cell_6334_6561 (k : ℕ) : Options (6334+6561*k) := @directAt 6334 6561 6334 6561 coupon966 0 1 rfl rfl k

theorem cell_1960_2187 : ∀ k, Options (1960+2187*k) :=
  split (r:=1960) (m:=2187) cell_1960_6561 cell_4147_6561 cell_6334_6561

theorem cell_502_729 : ∀ k, Options (502+729*k) :=
  split (r:=502) (m:=729) cell_502_2187 cell_1231_2187 cell_1960_2187

theorem cell_16_243 : ∀ k, Options (16+243*k) :=
  split (r:=16) (m:=243) cell_16_729 cell_259_729 cell_502_729

theorem cell_97_6561 (k : ℕ) : Options (97+6561*k) := @directAt 97 6561 97 6561 coupon968 0 1 rfl rfl k

theorem cell_2284_6561 (k : ℕ) : Options (2284+6561*k) := @directAt 2284 6561 2284 6561 coupon969 0 1 rfl rfl k

theorem cell_4471_19683 (k : ℕ) : Options (4471+19683*k) := @directAt 4471 19683 4471 19683 coupon970 0 1 rfl rfl k

theorem cell_11032_19683 (k : ℕ) : Options (11032+19683*k) := @directAt 11032 19683 11032 19683 coupon971 0 1 rfl rfl k

theorem cell_17593_19683 (k : ℕ) : Options (17593+19683*k) := @signedAt 17593 19683 97 2187 17593 19683 coupon967 coupon972 8 9 0 1 rfl rfl rfl rfl k

theorem cell_4471_6561 : ∀ k, Options (4471+6561*k) :=
  split (r:=4471) (m:=6561) cell_4471_19683 cell_11032_19683 cell_17593_19683

theorem cell_97_2187 : ∀ k, Options (97+2187*k) :=
  split (r:=97) (m:=2187) cell_97_6561 cell_2284_6561 cell_4471_6561

theorem cell_826_6561 (k : ℕ) : Options (826+6561*k) := @directAt 826 6561 826 6561 coupon973 0 1 rfl rfl k

theorem cell_3013_6561 (k : ℕ) : Options (3013+6561*k) := @directAt 3013 6561 3013 6561 coupon974 0 1 rfl rfl k

theorem cell_5200_6561 (k : ℕ) : Options (5200+6561*k) := @directAt 5200 6561 5200 6561 coupon975 0 1 rfl rfl k

theorem cell_826_2187 : ∀ k, Options (826+2187*k) :=
  split (r:=826) (m:=2187) cell_826_6561 cell_3013_6561 cell_5200_6561

theorem cell_1555_2187 (k : ℕ) : Options (1555+2187*k) := @directAt 1555 2187 1555 2187 coupon976 0 1 rfl rfl k

theorem cell_97_729 : ∀ k, Options (97+729*k) :=
  split (r:=97) (m:=729) cell_97_2187 cell_826_2187 cell_1555_2187

theorem cell_340_6561 (k : ℕ) : Options (340+6561*k) := @signedAt 340 6561 340 6561 340 2187 coupon978 coupon977 0 1 0 3 rfl rfl rfl rfl k

theorem cell_2527_6561 (k : ℕ) : Options (2527+6561*k) := @directAt 2527 6561 2527 6561 coupon979 0 1 rfl rfl k

theorem cell_4714_19683 (k : ℕ) : Options (4714+19683*k) := @signedAt 4714 19683 4714 19683 340 2187 coupon980 coupon977 0 1 2 9 rfl rfl rfl rfl k

theorem cell_11275_19683 (k : ℕ) : Options (11275+19683*k) := @signedAt 11275 19683 11275 19683 340 2187 coupon981 coupon977 0 1 5 9 rfl rfl rfl rfl k

theorem cell_17836_19683 (k : ℕ) : Options (17836+19683*k) := @signedAt 17836 19683 17836 19683 340 2187 coupon982 coupon977 0 1 8 9 rfl rfl rfl rfl k

theorem cell_4714_6561 : ∀ k, Options (4714+6561*k) :=
  split (r:=4714) (m:=6561) cell_4714_19683 cell_11275_19683 cell_17836_19683

theorem cell_340_2187 : ∀ k, Options (340+2187*k) :=
  split (r:=340) (m:=2187) cell_340_6561 cell_2527_6561 cell_4714_6561

theorem cell_1069_6561 (k : ℕ) : Options (1069+6561*k) := @directAt 1069 6561 1069 6561 coupon983 0 1 rfl rfl k

theorem cell_3256_6561 (k : ℕ) : Options (3256+6561*k) := @directAt 3256 6561 3256 6561 coupon984 0 1 rfl rfl k

theorem cell_5443_6561 (k : ℕ) : Options (5443+6561*k) := @directAt 5443 6561 5443 6561 coupon985 0 1 rfl rfl k

theorem cell_1069_2187 : ∀ k, Options (1069+2187*k) :=
  split (r:=1069) (m:=2187) cell_1069_6561 cell_3256_6561 cell_5443_6561

theorem cell_1798_2187 (k : ℕ) : Options (1798+2187*k) := @directAt 1798 2187 1798 2187 coupon986 0 1 rfl rfl k

theorem cell_340_729 : ∀ k, Options (340+729*k) :=
  split (r:=340) (m:=729) cell_340_2187 cell_1069_2187 cell_1798_2187

theorem cell_583_729 (k : ℕ) : Options (583+729*k) := @directAt 583 729 583 729 coupon987 0 1 rfl rfl k

theorem cell_97_243 : ∀ k, Options (97+243*k) :=
  split (r:=97) (m:=243) cell_97_729 cell_340_729 cell_583_729

theorem cell_178_729 (k : ℕ) : Options (178+729*k) := @directAt 178 729 178 729 coupon989 0 1 rfl rfl k

theorem cell_421_6561 (k : ℕ) : Options (421+6561*k) := @directAt 421 6561 421 6561 coupon990 0 1 rfl rfl k

theorem cell_2608_59049 (k : ℕ) : Options (2608+59049*k) := @signedAt 2608 59049 2608 59049 178 243 coupon991 coupon988 0 1 10 243 rfl rfl rfl rfl k

theorem cell_22291_59049 (k : ℕ) : Options (22291+59049*k) := @directAt 22291 59049 22291 59049 coupon992 0 1 rfl rfl k

theorem cell_41974_59049 (k : ℕ) : Options (41974+59049*k) := @directAt 41974 59049 41974 59049 coupon993 0 1 rfl rfl k

theorem cell_2608_19683 : ∀ k, Options (2608+19683*k) :=
  split (r:=2608) (m:=19683) cell_2608_59049 cell_22291_59049 cell_41974_59049

theorem cell_9169_19683 (k : ℕ) : Options (9169+19683*k) := @directAt 9169 19683 9169 19683 coupon994 0 1 rfl rfl k

theorem cell_15730_19683 (k : ℕ) : Options (15730+19683*k) := @signedAt 15730 19683 15730 19683 178 243 coupon995 coupon988 0 1 64 81 rfl rfl rfl rfl k

theorem cell_2608_6561 : ∀ k, Options (2608+6561*k) :=
  split (r:=2608) (m:=6561) cell_2608_19683 cell_9169_19683 cell_15730_19683

theorem cell_4795_6561 (k : ℕ) : Options (4795+6561*k) := @directAt 4795 6561 4795 6561 coupon996 0 1 rfl rfl k

theorem cell_421_2187 : ∀ k, Options (421+2187*k) :=
  split (r:=421) (m:=2187) cell_421_6561 cell_2608_6561 cell_4795_6561

theorem cell_1150_6561 (k : ℕ) : Options (1150+6561*k) := @directAt 1150 6561 1150 6561 coupon997 0 1 rfl rfl k

theorem cell_3337_6561 (k : ℕ) : Options (3337+6561*k) := @directAt 3337 6561 3337 6561 coupon998 0 1 rfl rfl k

theorem cell_5524_6561 (k : ℕ) : Options (5524+6561*k) := @directAt 5524 6561 5524 6561 coupon999 0 1 rfl rfl k

theorem cell_1150_2187 : ∀ k, Options (1150+2187*k) :=
  split (r:=1150) (m:=2187) cell_1150_6561 cell_3337_6561 cell_5524_6561

theorem cell_1879_2187 (k : ℕ) : Options (1879+2187*k) := @directAt 1879 2187 1879 2187 coupon1000 0 1 rfl rfl k

theorem cell_421_729 : ∀ k, Options (421+729*k) :=
  split (r:=421) (m:=729) cell_421_2187 cell_1150_2187 cell_1879_2187

theorem cell_664_729 (k : ℕ) : Options (664+729*k) := @directAt 664 729 664 729 coupon1001 0 1 rfl rfl k

theorem cell_178_243 : ∀ k, Options (178+243*k) :=
  split (r:=178) (m:=243) cell_178_729 cell_421_729 cell_664_729

theorem cell_16_81 : ∀ k, Options (16+81*k) :=
  split (r:=16) (m:=81) cell_16_243 cell_97_243 cell_178_243

theorem cell_43_243 (k : ℕ) : Options (43+243*k) := @directAt 43 243 43 243 coupon1002 0 1 rfl rfl k

theorem cell_124_243 (k : ℕ) : Options (124+243*k) := @directAt 124 243 124 243 coupon1003 0 1 rfl rfl k

theorem cell_205_2187 (k : ℕ) : Options (205+2187*k) := @directAt 205 2187 205 2187 coupon1004 0 1 rfl rfl k

theorem cell_934_2187 (k : ℕ) : Options (934+2187*k) := @signedAt 934 2187 934 2187 934 2187 coupon1005 coupon1006 0 1 0 1 rfl rfl rfl rfl k

theorem cell_1663_2187 (k : ℕ) : Options (1663+2187*k) := @directAt 1663 2187 1663 2187 coupon1007 0 1 rfl rfl k

theorem cell_205_729 : ∀ k, Options (205+729*k) :=
  split (r:=205) (m:=729) cell_205_2187 cell_934_2187 cell_1663_2187

theorem cell_448_2187 (k : ℕ) : Options (448+2187*k) := @directAt 448 2187 448 2187 coupon1008 0 1 rfl rfl k

theorem cell_1177_2187 (k : ℕ) : Options (1177+2187*k) := @directAt 1177 2187 1177 2187 coupon1009 0 1 rfl rfl k

theorem cell_1906_2187 (k : ℕ) : Options (1906+2187*k) := @directAt 1906 2187 1906 2187 coupon1010 0 1 rfl rfl k

theorem cell_448_729 : ∀ k, Options (448+729*k) :=
  split (r:=448) (m:=729) cell_448_2187 cell_1177_2187 cell_1906_2187

theorem cell_691_729 (k : ℕ) : Options (691+729*k) := @directAt 691 729 691 729 coupon1011 0 1 rfl rfl k

theorem cell_205_243 : ∀ k, Options (205+243*k) :=
  split (r:=205) (m:=243) cell_205_729 cell_448_729 cell_691_729

theorem cell_43_81 : ∀ k, Options (43+81*k) :=
  split (r:=43) (m:=81) cell_43_243 cell_124_243 cell_205_243

theorem cell_70_243 (k : ℕ) : Options (70+243*k) := @directAt 70 243 70 243 coupon1012 0 1 rfl rfl k

theorem cell_151_6561 (k : ℕ) : Options (151+6561*k) := @signedAt 151 6561 151 243 151 6561 coupon1013 coupon1014 0 27 0 1 rfl rfl rfl rfl k

theorem cell_2338_19683 (k : ℕ) : Options (2338+19683*k) := @signedAt 2338 19683 151 243 2338 19683 coupon1013 coupon1015 9 81 0 1 rfl rfl rfl rfl k

theorem cell_8899_19683 (k : ℕ) : Options (8899+19683*k) := @directAt 8899 19683 8899 19683 coupon1016 0 1 rfl rfl k

theorem cell_15460_19683 (k : ℕ) : Options (15460+19683*k) := @signedAt 15460 19683 151 243 15460 19683 coupon1013 coupon1017 63 81 0 1 rfl rfl rfl rfl k

theorem cell_2338_6561 : ∀ k, Options (2338+6561*k) :=
  split (r:=2338) (m:=6561) cell_2338_19683 cell_8899_19683 cell_15460_19683

theorem cell_4525_19683 (k : ℕ) : Options (4525+19683*k) := @directAt 4525 19683 4525 19683 coupon1018 0 1 rfl rfl k

theorem cell_11086_19683 (k : ℕ) : Options (11086+19683*k) := @directAt 11086 19683 11086 19683 coupon1019 0 1 rfl rfl k

theorem cell_17647_19683 (k : ℕ) : Options (17647+19683*k) := @signedAt 17647 19683 151 243 17647 19683 coupon1013 coupon1020 72 81 0 1 rfl rfl rfl rfl k

theorem cell_4525_6561 : ∀ k, Options (4525+6561*k) :=
  split (r:=4525) (m:=6561) cell_4525_19683 cell_11086_19683 cell_17647_19683

theorem cell_151_2187 : ∀ k, Options (151+2187*k) :=
  split (r:=151) (m:=2187) cell_151_6561 cell_2338_6561 cell_4525_6561

theorem cell_880_2187 (k : ℕ) : Options (880+2187*k) := @directAt 880 2187 880 2187 coupon1021 0 1 rfl rfl k

theorem cell_1609_6561 (k : ℕ) : Options (1609+6561*k) := @directAt 1609 6561 1609 6561 coupon1022 0 1 rfl rfl k

theorem cell_3796_6561 (k : ℕ) : Options (3796+6561*k) := @directAt 3796 6561 3796 6561 coupon1023 0 1 rfl rfl k

theorem cell_5983_6561 (k : ℕ) : Options (5983+6561*k) := @directAt 5983 6561 5983 6561 coupon1024 0 1 rfl rfl k

theorem cell_1609_2187 : ∀ k, Options (1609+2187*k) :=
  split (r:=1609) (m:=2187) cell_1609_6561 cell_3796_6561 cell_5983_6561

theorem cell_151_729 : ∀ k, Options (151+729*k) :=
  split (r:=151) (m:=729) cell_151_2187 cell_880_2187 cell_1609_2187

theorem cell_394_729 (k : ℕ) : Options (394+729*k) := @directAt 394 729 394 729 coupon1025 0 1 rfl rfl k

theorem cell_637_729 (k : ℕ) : Options (637+729*k) := @directAt 637 729 637 729 coupon1026 0 1 rfl rfl k

theorem cell_151_243 : ∀ k, Options (151+243*k) :=
  split (r:=151) (m:=243) cell_151_729 cell_394_729 cell_637_729

theorem cell_232_243 (k : ℕ) : Options (232+243*k) := @signedAt 232 243 232 243 232 243 coupon1027 coupon1028 0 1 0 1 rfl rfl rfl rfl k

theorem cell_70_81 : ∀ k, Options (70+81*k) :=
  split (r:=70) (m:=81) cell_70_243 cell_151_243 cell_232_243

theorem cell_16_27 : ∀ k, Options (16+27*k) :=
  split (r:=16) (m:=27) cell_16_81 cell_43_81 cell_70_81

end CollatzConjecture.Row314Exact62Coupons
