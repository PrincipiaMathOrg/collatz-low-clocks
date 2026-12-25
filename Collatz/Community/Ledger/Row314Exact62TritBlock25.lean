import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants25
import Collatz.Community.Ledger.Row314Exact62Grants26
import Collatz.Community.Ledger.Row314Exact62Grants27
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_25_81 (k : ℕ) : Options (25+81*k) := @directAt 25 81 25 81 coupon1029 0 1 rfl rfl k

theorem cell_52_243 (k : ℕ) : Options (52+243*k) := @directAt 52 243 52 243 coupon1030 0 1 rfl rfl k

theorem cell_133_2187 (k : ℕ) : Options (133+2187*k) := @signedAt 133 2187 133 243 133 2187 coupon1031 coupon1032 0 9 0 1 rfl rfl rfl rfl k

theorem cell_862_19683 (k : ℕ) : Options (862+19683*k) := @directAt 862 19683 862 19683 coupon1033 0 1 rfl rfl k

theorem cell_7423_19683 (k : ℕ) : Options (7423+19683*k) := @directAt 7423 19683 7423 19683 coupon1034 0 1 rfl rfl k

theorem cell_13984_19683 (k : ℕ) : Options (13984+19683*k) := @directAt 13984 19683 13984 19683 coupon1035 0 1 rfl rfl k

theorem cell_862_6561 : ∀ k, Options (862+6561*k) :=
  split (r:=862) (m:=6561) cell_862_19683 cell_7423_19683 cell_13984_19683

theorem cell_3049_59049 (k : ℕ) : Options (3049+59049*k) := @directAt 3049 59049 3049 59049 coupon1036 0 1 rfl rfl k

theorem cell_22732_59049 (k : ℕ) : Options (22732+59049*k) := @directAt 22732 59049 22732 59049 coupon1037 0 1 rfl rfl k

theorem cell_42415_59049 (k : ℕ) : Options (42415+59049*k) := @directAt 42415 59049 42415 59049 coupon1038 0 1 rfl rfl k

theorem cell_3049_19683 : ∀ k, Options (3049+19683*k) :=
  split (r:=3049) (m:=19683) cell_3049_59049 cell_22732_59049 cell_42415_59049

theorem cell_9610_19683 (k : ℕ) : Options (9610+19683*k) := @directAt 9610 19683 9610 19683 coupon1039 0 1 rfl rfl k

theorem cell_16171_19683 (k : ℕ) : Options (16171+19683*k) := @directAt 16171 19683 16171 19683 coupon1040 0 1 rfl rfl k

theorem cell_3049_6561 : ∀ k, Options (3049+6561*k) :=
  split (r:=3049) (m:=6561) cell_3049_19683 cell_9610_19683 cell_16171_19683

theorem cell_5236_6561 (k : ℕ) : Options (5236+6561*k) := @directAt 5236 6561 5236 6561 coupon1041 0 1 rfl rfl k

theorem cell_862_2187 : ∀ k, Options (862+2187*k) :=
  split (r:=862) (m:=2187) cell_862_6561 cell_3049_6561 cell_5236_6561

theorem cell_1591_6561 (k : ℕ) : Options (1591+6561*k) := @directAt 1591 6561 1591 6561 coupon1042 0 1 rfl rfl k

theorem cell_3778_6561 (k : ℕ) : Options (3778+6561*k) := @directAt 3778 6561 3778 6561 coupon1043 0 1 rfl rfl k

theorem cell_5965_6561 (k : ℕ) : Options (5965+6561*k) := @directAt 5965 6561 5965 6561 coupon1044 0 1 rfl rfl k

theorem cell_1591_2187 : ∀ k, Options (1591+2187*k) :=
  split (r:=1591) (m:=2187) cell_1591_6561 cell_3778_6561 cell_5965_6561

theorem cell_133_729 : ∀ k, Options (133+729*k) :=
  split (r:=133) (m:=729) cell_133_2187 cell_862_2187 cell_1591_2187

theorem cell_376_2187 (k : ℕ) : Options (376+2187*k) := @signedAt 376 2187 133 243 376 2187 coupon1031 coupon1045 1 9 0 1 rfl rfl rfl rfl k

theorem cell_1105_6561 (k : ℕ) : Options (1105+6561*k) := @directAt 1105 6561 1105 6561 coupon1046 0 1 rfl rfl k

theorem cell_3292_19683 (k : ℕ) : Options (3292+19683*k) := @directAt 3292 19683 3292 19683 coupon1047 0 1 rfl rfl k

theorem cell_9853_19683 (k : ℕ) : Options (9853+19683*k) := @directAt 9853 19683 9853 19683 coupon1048 0 1 rfl rfl k

theorem cell_16414_19683 (k : ℕ) : Options (16414+19683*k) := @directAt 16414 19683 16414 19683 coupon1049 0 1 rfl rfl k

theorem cell_3292_6561 : ∀ k, Options (3292+6561*k) :=
  split (r:=3292) (m:=6561) cell_3292_19683 cell_9853_19683 cell_16414_19683

theorem cell_5479_19683 (k : ℕ) : Options (5479+19683*k) := @signedAt 5479 19683 133 243 5479 19683 coupon1031 coupon1050 22 81 0 1 rfl rfl rfl rfl k

theorem cell_12040_19683 (k : ℕ) : Options (12040+19683*k) := @directAt 12040 19683 12040 19683 coupon1051 0 1 rfl rfl k

theorem cell_18601_59049 (k : ℕ) : Options (18601+59049*k) := @directAt 18601 59049 18601 59049 coupon1052 0 1 rfl rfl k

theorem cell_38284_59049 (k : ℕ) : Options (38284+59049*k) := @directAt 38284 59049 38284 59049 coupon1053 0 1 rfl rfl k

theorem cell_57967_59049 (k : ℕ) : Options (57967+59049*k) := @directAt 57967 59049 57967 59049 coupon1054 0 1 rfl rfl k

theorem cell_18601_19683 : ∀ k, Options (18601+19683*k) :=
  split (r:=18601) (m:=19683) cell_18601_59049 cell_38284_59049 cell_57967_59049

theorem cell_5479_6561 : ∀ k, Options (5479+6561*k) :=
  split (r:=5479) (m:=6561) cell_5479_19683 cell_12040_19683 cell_18601_19683

theorem cell_1105_2187 : ∀ k, Options (1105+2187*k) :=
  split (r:=1105) (m:=2187) cell_1105_6561 cell_3292_6561 cell_5479_6561

theorem cell_1834_2187 (k : ℕ) : Options (1834+2187*k) := @directAt 1834 2187 1834 2187 coupon1055 0 1 rfl rfl k

theorem cell_376_729 : ∀ k, Options (376+729*k) :=
  split (r:=376) (m:=729) cell_376_2187 cell_1105_2187 cell_1834_2187

theorem cell_619_2187 (k : ℕ) : Options (619+2187*k) := @signedAt 619 2187 133 243 619 2187 coupon1031 coupon1056 2 9 0 1 rfl rfl rfl rfl k

theorem cell_1348_19683 (k : ℕ) : Options (1348+19683*k) := @directAt 1348 19683 1348 19683 coupon1057 0 1 rfl rfl k

theorem cell_7909_59049 (k : ℕ) : Options (7909+59049*k) := @signedAt 7909 59049 133 243 7909 59049 coupon1031 coupon1058 32 243 0 1 rfl rfl rfl rfl k

theorem cell_27592_59049 (k : ℕ) : Options (27592+59049*k) := @directAt 27592 59049 27592 59049 coupon1059 0 1 rfl rfl k

theorem cell_47275_59049 (k : ℕ) : Options (47275+59049*k) := @signedAt 47275 59049 133 243 47275 59049 coupon1031 coupon1060 194 243 0 1 rfl rfl rfl rfl k

theorem cell_7909_19683 : ∀ k, Options (7909+19683*k) :=
  split (r:=7909) (m:=19683) cell_7909_59049 cell_27592_59049 cell_47275_59049

theorem cell_14470_19683 (k : ℕ) : Options (14470+19683*k) := @directAt 14470 19683 14470 19683 coupon1061 0 1 rfl rfl k

theorem cell_1348_6561 : ∀ k, Options (1348+6561*k) :=
  split (r:=1348) (m:=6561) cell_1348_19683 cell_7909_19683 cell_14470_19683

theorem cell_3535_6561 (k : ℕ) : Options (3535+6561*k) := @directAt 3535 6561 3535 6561 coupon1062 0 1 rfl rfl k

theorem cell_5722_6561 (k : ℕ) : Options (5722+6561*k) := @signedAt 5722 6561 133 243 5722 6561 coupon1031 coupon1063 23 27 0 1 rfl rfl rfl rfl k

theorem cell_1348_2187 : ∀ k, Options (1348+2187*k) :=
  split (r:=1348) (m:=2187) cell_1348_6561 cell_3535_6561 cell_5722_6561

theorem cell_2077_6561 (k : ℕ) : Options (2077+6561*k) := @directAt 2077 6561 2077 6561 coupon1064 0 1 rfl rfl k

theorem cell_4264_6561 (k : ℕ) : Options (4264+6561*k) := @directAt 4264 6561 4264 6561 coupon1065 0 1 rfl rfl k

theorem cell_6451_6561 (k : ℕ) : Options (6451+6561*k) := @directAt 6451 6561 6451 6561 coupon1066 0 1 rfl rfl k

theorem cell_2077_2187 : ∀ k, Options (2077+2187*k) :=
  split (r:=2077) (m:=2187) cell_2077_6561 cell_4264_6561 cell_6451_6561

theorem cell_619_729 : ∀ k, Options (619+729*k) :=
  split (r:=619) (m:=729) cell_619_2187 cell_1348_2187 cell_2077_2187

theorem cell_133_243 : ∀ k, Options (133+243*k) :=
  split (r:=133) (m:=243) cell_133_729 cell_376_729 cell_619_729

theorem cell_214_59049 (k : ℕ) : Options (214+59049*k) := @directAt 214 59049 214 59049 coupon1068 0 1 rfl rfl k

theorem cell_19897_59049 (k : ℕ) : Options (19897+59049*k) := @directAt 19897 59049 19897 59049 coupon1069 0 1 rfl rfl k

theorem cell_39580_59049 (k : ℕ) : Options (39580+59049*k) := @directAt 39580 59049 39580 59049 coupon1070 0 1 rfl rfl k

theorem cell_214_19683 : ∀ k, Options (214+19683*k) :=
  split (r:=214) (m:=19683) cell_214_59049 cell_19897_59049 cell_39580_59049

theorem cell_6775_19683 (k : ℕ) : Options (6775+19683*k) := @signedAt 6775 19683 6775 19683 214 2187 coupon1071 coupon1067 0 1 3 9 rfl rfl rfl rfl k

theorem cell_13336_19683 (k : ℕ) : Options (13336+19683*k) := @directAt 13336 19683 13336 19683 coupon1072 0 1 rfl rfl k

theorem cell_214_6561 : ∀ k, Options (214+6561*k) :=
  split (r:=214) (m:=6561) cell_214_19683 cell_6775_19683 cell_13336_19683

theorem cell_2401_19683 (k : ℕ) : Options (2401+19683*k) := @signedAt 2401 19683 2401 19683 214 2187 coupon1073 coupon1067 0 1 1 9 rfl rfl rfl rfl k

theorem cell_8962_19683 (k : ℕ) : Options (8962+19683*k) := @directAt 8962 19683 8962 19683 coupon1074 0 1 rfl rfl k

theorem cell_15523_19683 (k : ℕ) : Options (15523+19683*k) := @directAt 15523 19683 15523 19683 coupon1075 0 1 rfl rfl k

theorem cell_2401_6561 : ∀ k, Options (2401+6561*k) :=
  split (r:=2401) (m:=6561) cell_2401_19683 cell_8962_19683 cell_15523_19683

theorem cell_4588_6561 (k : ℕ) : Options (4588+6561*k) := @signedAt 4588 6561 4588 6561 214 2187 coupon1076 coupon1067 0 1 2 3 rfl rfl rfl rfl k

theorem cell_214_2187 : ∀ k, Options (214+2187*k) :=
  split (r:=214) (m:=2187) cell_214_6561 cell_2401_6561 cell_4588_6561

theorem cell_943_2187 (k : ℕ) : Options (943+2187*k) := @directAt 943 2187 943 2187 coupon1077 0 1 rfl rfl k

theorem cell_1672_2187 (k : ℕ) : Options (1672+2187*k) := @signedAt 1672 2187 1672 2187 1672 2187 coupon1078 coupon1079 0 1 0 1 rfl rfl rfl rfl k

theorem cell_214_729 : ∀ k, Options (214+729*k) :=
  split (r:=214) (m:=729) cell_214_2187 cell_943_2187 cell_1672_2187

theorem cell_457_2187 (k : ℕ) : Options (457+2187*k) := @directAt 457 2187 457 2187 coupon1080 0 1 rfl rfl k

theorem cell_1186_2187 (k : ℕ) : Options (1186+2187*k) := @directAt 1186 2187 1186 2187 coupon1081 0 1 rfl rfl k

theorem cell_1915_2187 (k : ℕ) : Options (1915+2187*k) := @directAt 1915 2187 1915 2187 coupon1082 0 1 rfl rfl k

theorem cell_457_729 : ∀ k, Options (457+729*k) :=
  split (r:=457) (m:=729) cell_457_2187 cell_1186_2187 cell_1915_2187

theorem cell_700_2187 (k : ℕ) : Options (700+2187*k) := @directAt 700 2187 700 2187 coupon1083 0 1 rfl rfl k

theorem cell_1429_19683 (k : ℕ) : Options (1429+19683*k) := @signedAt 1429 19683 1429 19683 1429 6561 coupon1085 coupon1084 0 1 0 3 rfl rfl rfl rfl k

theorem cell_7990_19683 (k : ℕ) : Options (7990+19683*k) := @directAt 7990 19683 7990 19683 coupon1086 0 1 rfl rfl k

theorem cell_14551_19683 (k : ℕ) : Options (14551+19683*k) := @directAt 14551 19683 14551 19683 coupon1087 0 1 rfl rfl k

theorem cell_1429_6561 : ∀ k, Options (1429+6561*k) :=
  split (r:=1429) (m:=6561) cell_1429_19683 cell_7990_19683 cell_14551_19683

theorem cell_3616_6561 (k : ℕ) : Options (3616+6561*k) := @directAt 3616 6561 3616 6561 coupon1088 0 1 rfl rfl k

theorem cell_5803_19683 (k : ℕ) : Options (5803+19683*k) := @directAt 5803 19683 5803 19683 coupon1089 0 1 rfl rfl k

theorem cell_12364_19683 (k : ℕ) : Options (12364+19683*k) := @directAt 12364 19683 12364 19683 coupon1090 0 1 rfl rfl k

theorem cell_18925_19683 (k : ℕ) : Options (18925+19683*k) := @directAt 18925 19683 18925 19683 coupon1091 0 1 rfl rfl k

theorem cell_5803_6561 : ∀ k, Options (5803+6561*k) :=
  split (r:=5803) (m:=6561) cell_5803_19683 cell_12364_19683 cell_18925_19683

theorem cell_1429_2187 : ∀ k, Options (1429+2187*k) :=
  split (r:=1429) (m:=2187) cell_1429_6561 cell_3616_6561 cell_5803_6561

theorem cell_2158_2187 (k : ℕ) : Options (2158+2187*k) := @signedAt 2158 2187 2158 2187 2158 2187 coupon1092 coupon1093 0 1 0 1 rfl rfl rfl rfl k

theorem cell_700_729 : ∀ k, Options (700+729*k) :=
  split (r:=700) (m:=729) cell_700_2187 cell_1429_2187 cell_2158_2187

theorem cell_214_243 : ∀ k, Options (214+243*k) :=
  split (r:=214) (m:=243) cell_214_729 cell_457_729 cell_700_729

theorem cell_52_81 : ∀ k, Options (52+81*k) :=
  split (r:=52) (m:=81) cell_52_243 cell_133_243 cell_214_243

theorem cell_79_243 (k : ℕ) : Options (79+243*k) := @directAt 79 243 79 243 coupon1094 0 1 rfl rfl k

theorem cell_160_243 (k : ℕ) : Options (160+243*k) := @directAt 160 243 160 243 coupon1095 0 1 rfl rfl k

theorem cell_241_243 (k : ℕ) : Options (241+243*k) := @directAt 241 243 241 243 coupon1096 0 1 rfl rfl k

theorem cell_79_81 : ∀ k, Options (79+81*k) :=
  split (r:=79) (m:=81) cell_79_243 cell_160_243 cell_241_243

theorem cell_25_27 : ∀ k, Options (25+27*k) :=
  split (r:=25) (m:=27) cell_25_81 cell_52_81 cell_79_81

end CollatzConjecture.Row314Exact62Coupons
