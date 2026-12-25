import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants21
import Collatz.Community.Ledger.Row314Exact62Grants22
import Collatz.Community.Ledger.Row314Exact62Grants23
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_7_729 (k : ℕ) : Options (7+729*k) := @directAt 7 729 7 729 coupon878 0 1 rfl rfl k

theorem cell_250_2187 (k : ℕ) : Options (250+2187*k) := @signedAt 250 2187 250 2187 250 2187 coupon879 coupon880 0 1 0 1 rfl rfl rfl rfl k

theorem cell_979_6561 (k : ℕ) : Options (979+6561*k) := @directAt 979 6561 979 6561 coupon881 0 1 rfl rfl k

theorem cell_3166_6561 (k : ℕ) : Options (3166+6561*k) := @directAt 3166 6561 3166 6561 coupon882 0 1 rfl rfl k

theorem cell_5353_19683 (k : ℕ) : Options (5353+19683*k) := @directAt 5353 19683 5353 19683 coupon884 0 1 rfl rfl k

theorem cell_11914_19683 (k : ℕ) : Options (11914+19683*k) := @directAt 11914 19683 11914 19683 coupon885 0 1 rfl rfl k

theorem cell_18475_19683 (k : ℕ) : Options (18475+19683*k) := @signedAt 18475 19683 5353 6561 18475 19683 coupon883 coupon886 2 3 0 1 rfl rfl rfl rfl k

theorem cell_5353_6561 : ∀ k, Options (5353+6561*k) :=
  split (r:=5353) (m:=6561) cell_5353_19683 cell_11914_19683 cell_18475_19683

theorem cell_979_2187 : ∀ k, Options (979+2187*k) :=
  split (r:=979) (m:=2187) cell_979_6561 cell_3166_6561 cell_5353_6561

theorem cell_1708_2187 (k : ℕ) : Options (1708+2187*k) := @directAt 1708 2187 1708 2187 coupon887 0 1 rfl rfl k

theorem cell_250_729 : ∀ k, Options (250+729*k) :=
  split (r:=250) (m:=729) cell_250_2187 cell_979_2187 cell_1708_2187

theorem cell_493_2187 (k : ℕ) : Options (493+2187*k) := @signedAt 493 2187 493 729 493 2187 coupon888 coupon889 0 3 0 1 rfl rfl rfl rfl k

theorem cell_1222_6561 (k : ℕ) : Options (1222+6561*k) := @directAt 1222 6561 1222 6561 coupon890 0 1 rfl rfl k

theorem cell_3409_6561 (k : ℕ) : Options (3409+6561*k) := @signedAt 3409 6561 493 729 3409 6561 coupon888 coupon891 4 9 0 1 rfl rfl rfl rfl k

theorem cell_5596_6561 (k : ℕ) : Options (5596+6561*k) := @signedAt 5596 6561 493 729 5596 6561 coupon888 coupon892 7 9 0 1 rfl rfl rfl rfl k

theorem cell_1222_2187 : ∀ k, Options (1222+2187*k) :=
  split (r:=1222) (m:=2187) cell_1222_6561 cell_3409_6561 cell_5596_6561

theorem cell_1951_2187 (k : ℕ) : Options (1951+2187*k) := @directAt 1951 2187 1951 2187 coupon893 0 1 rfl rfl k

theorem cell_493_729 : ∀ k, Options (493+729*k) :=
  split (r:=493) (m:=729) cell_493_2187 cell_1222_2187 cell_1951_2187

theorem cell_7_243 : ∀ k, Options (7+243*k) :=
  split (r:=7) (m:=243) cell_7_729 cell_250_729 cell_493_729

theorem cell_88_2187 (k : ℕ) : Options (88+2187*k) := @directAt 88 2187 88 2187 coupon894 0 1 rfl rfl k

theorem cell_817_6561 (k : ℕ) : Options (817+6561*k) := @directAt 817 6561 817 6561 coupon896 0 1 rfl rfl k

theorem cell_3004_19683 (k : ℕ) : Options (3004+19683*k) := @signedAt 3004 19683 817 2187 3004 19683 coupon895 coupon897 1 9 0 1 rfl rfl rfl rfl k

theorem cell_9565_19683 (k : ℕ) : Options (9565+19683*k) := @directAt 9565 19683 9565 19683 coupon898 0 1 rfl rfl k

theorem cell_16126_19683 (k : ℕ) : Options (16126+19683*k) := @signedAt 16126 19683 817 2187 16126 19683 coupon895 coupon899 7 9 0 1 rfl rfl rfl rfl k

theorem cell_3004_6561 : ∀ k, Options (3004+6561*k) :=
  split (r:=3004) (m:=6561) cell_3004_19683 cell_9565_19683 cell_16126_19683

theorem cell_5191_6561 (k : ℕ) : Options (5191+6561*k) := @signedAt 5191 6561 817 2187 5191 6561 coupon895 coupon900 2 3 0 1 rfl rfl rfl rfl k

theorem cell_817_2187 : ∀ k, Options (817+2187*k) :=
  split (r:=817) (m:=2187) cell_817_6561 cell_3004_6561 cell_5191_6561

theorem cell_1546_6561 (k : ℕ) : Options (1546+6561*k) := @directAt 1546 6561 1546 6561 coupon901 0 1 rfl rfl k

theorem cell_3733_6561 (k : ℕ) : Options (3733+6561*k) := @directAt 3733 6561 3733 6561 coupon902 0 1 rfl rfl k

theorem cell_5920_6561 (k : ℕ) : Options (5920+6561*k) := @directAt 5920 6561 5920 6561 coupon903 0 1 rfl rfl k

theorem cell_1546_2187 : ∀ k, Options (1546+2187*k) :=
  split (r:=1546) (m:=2187) cell_1546_6561 cell_3733_6561 cell_5920_6561

theorem cell_88_729 : ∀ k, Options (88+729*k) :=
  split (r:=88) (m:=729) cell_88_2187 cell_817_2187 cell_1546_2187

theorem cell_331_6561 (k : ℕ) : Options (331+6561*k) := @directAt 331 6561 331 6561 coupon904 0 1 rfl rfl k

theorem cell_2518_19683 (k : ℕ) : Options (2518+19683*k) := @directAt 2518 19683 2518 19683 coupon905 0 1 rfl rfl k

theorem cell_9079_59049 (k : ℕ) : Options (9079+59049*k) := @directAt 9079 59049 9079 59049 coupon906 0 1 rfl rfl k

theorem cell_28762_59049 (k : ℕ) : Options (28762+59049*k) := @directAt 28762 59049 28762 59049 coupon907 0 1 rfl rfl k

theorem cell_48445_59049 (k : ℕ) : Options (48445+59049*k) := @directAt 48445 59049 48445 59049 coupon908 0 1 rfl rfl k

theorem cell_9079_19683 : ∀ k, Options (9079+19683*k) :=
  split (r:=9079) (m:=19683) cell_9079_59049 cell_28762_59049 cell_48445_59049

theorem cell_15640_19683 (k : ℕ) : Options (15640+19683*k) := @directAt 15640 19683 15640 19683 coupon909 0 1 rfl rfl k

theorem cell_2518_6561 : ∀ k, Options (2518+6561*k) :=
  split (r:=2518) (m:=6561) cell_2518_19683 cell_9079_19683 cell_15640_19683

theorem cell_4705_6561 (k : ℕ) : Options (4705+6561*k) := @directAt 4705 6561 4705 6561 coupon910 0 1 rfl rfl k

theorem cell_331_2187 : ∀ k, Options (331+2187*k) :=
  split (r:=331) (m:=2187) cell_331_6561 cell_2518_6561 cell_4705_6561

theorem cell_1060_6561 (k : ℕ) : Options (1060+6561*k) := @directAt 1060 6561 1060 6561 coupon912 0 1 rfl rfl k

theorem cell_3247_19683 (k : ℕ) : Options (3247+19683*k) := @directAt 3247 19683 3247 19683 coupon913 0 1 rfl rfl k

theorem cell_9808_59049 (k : ℕ) : Options (9808+59049*k) := @directAt 9808 59049 9808 59049 coupon914 0 1 rfl rfl k

theorem cell_29491_59049 (k : ℕ) : Options (29491+59049*k) := @directAt 29491 59049 29491 59049 coupon915 0 1 rfl rfl k

theorem cell_49174_59049 (k : ℕ) : Options (49174+59049*k) := @signedAt 49174 59049 49174 59049 1060 2187 coupon916 coupon911 0 1 22 27 rfl rfl rfl rfl k

theorem cell_9808_19683 : ∀ k, Options (9808+19683*k) :=
  split (r:=9808) (m:=19683) cell_9808_59049 cell_29491_59049 cell_49174_59049

theorem cell_16369_19683 (k : ℕ) : Options (16369+19683*k) := @signedAt 16369 19683 16369 19683 1060 2187 coupon917 coupon911 0 1 7 9 rfl rfl rfl rfl k

theorem cell_3247_6561 : ∀ k, Options (3247+6561*k) :=
  split (r:=3247) (m:=6561) cell_3247_19683 cell_9808_19683 cell_16369_19683

theorem cell_5434_6561 (k : ℕ) : Options (5434+6561*k) := @signedAt 5434 6561 5434 6561 1060 2187 coupon918 coupon911 0 1 2 3 rfl rfl rfl rfl k

theorem cell_1060_2187 : ∀ k, Options (1060+2187*k) :=
  split (r:=1060) (m:=2187) cell_1060_6561 cell_3247_6561 cell_5434_6561

theorem cell_1789_2187 (k : ℕ) : Options (1789+2187*k) := @directAt 1789 2187 1789 2187 coupon919 0 1 rfl rfl k

theorem cell_331_729 : ∀ k, Options (331+729*k) :=
  split (r:=331) (m:=729) cell_331_2187 cell_1060_2187 cell_1789_2187

theorem cell_574_729 (k : ℕ) : Options (574+729*k) := @directAt 574 729 574 729 coupon920 0 1 rfl rfl k

theorem cell_88_243 : ∀ k, Options (88+243*k) :=
  split (r:=88) (m:=243) cell_88_729 cell_331_729 cell_574_729

theorem cell_169_243 (k : ℕ) : Options (169+243*k) := @directAt 169 243 169 243 coupon921 0 1 rfl rfl k

theorem cell_7_81 : ∀ k, Options (7+81*k) :=
  split (r:=7) (m:=81) cell_7_243 cell_88_243 cell_169_243

theorem cell_34_81 (k : ℕ) : Options (34+81*k) := @directAt 34 81 34 81 coupon922 0 1 rfl rfl k

theorem cell_61_729 (k : ℕ) : Options (61+729*k) := @directAt 61 729 61 729 coupon923 0 1 rfl rfl k

theorem cell_304_19683 (k : ℕ) : Options (304+19683*k) := @directAt 304 19683 304 19683 coupon925 0 1 rfl rfl k

theorem cell_6865_19683 (k : ℕ) : Options (6865+19683*k) := @directAt 6865 19683 6865 19683 coupon926 0 1 rfl rfl k

theorem cell_13426_19683 (k : ℕ) : Options (13426+19683*k) := @directAt 13426 19683 13426 19683 coupon927 0 1 rfl rfl k

theorem cell_304_6561 : ∀ k, Options (304+6561*k) :=
  split (r:=304) (m:=6561) cell_304_19683 cell_6865_19683 cell_13426_19683

theorem cell_2491_6561 (k : ℕ) : Options (2491+6561*k) := @signedAt 2491 6561 2491 6561 304 2187 coupon928 coupon924 0 1 1 3 rfl rfl rfl rfl k

theorem cell_4678_6561 (k : ℕ) : Options (4678+6561*k) := @directAt 4678 6561 4678 6561 coupon929 0 1 rfl rfl k

theorem cell_304_2187 : ∀ k, Options (304+2187*k) :=
  split (r:=304) (m:=2187) cell_304_6561 cell_2491_6561 cell_4678_6561

theorem cell_1033_6561 (k : ℕ) : Options (1033+6561*k) := @directAt 1033 6561 1033 6561 coupon930 0 1 rfl rfl k

theorem cell_3220_6561 (k : ℕ) : Options (3220+6561*k) := @directAt 3220 6561 3220 6561 coupon931 0 1 rfl rfl k

theorem cell_5407_19683 (k : ℕ) : Options (5407+19683*k) := @directAt 5407 19683 5407 19683 coupon933 0 1 rfl rfl k

theorem cell_11968_59049 (k : ℕ) : Options (11968+59049*k) := @directAt 11968 59049 11968 59049 coupon934 0 1 rfl rfl k

theorem cell_31651_59049 (k : ℕ) : Options (31651+59049*k) := @directAt 31651 59049 31651 59049 coupon935 0 1 rfl rfl k

theorem cell_51334_59049 (k : ℕ) : Options (51334+59049*k) := @directAt 51334 59049 51334 59049 coupon936 0 1 rfl rfl k

theorem cell_11968_19683 : ∀ k, Options (11968+19683*k) :=
  split (r:=11968) (m:=19683) cell_11968_59049 cell_31651_59049 cell_51334_59049

theorem cell_18529_19683 (k : ℕ) : Options (18529+19683*k) := @signedAt 18529 19683 18529 19683 5407 6561 coupon937 coupon932 0 1 2 3 rfl rfl rfl rfl k

theorem cell_5407_6561 : ∀ k, Options (5407+6561*k) :=
  split (r:=5407) (m:=6561) cell_5407_19683 cell_11968_19683 cell_18529_19683

theorem cell_1033_2187 : ∀ k, Options (1033+2187*k) :=
  split (r:=1033) (m:=2187) cell_1033_6561 cell_3220_6561 cell_5407_6561

theorem cell_1762_6561 (k : ℕ) : Options (1762+6561*k) := @directAt 1762 6561 1762 6561 coupon938 0 1 rfl rfl k

theorem cell_3949_6561 (k : ℕ) : Options (3949+6561*k) := @directAt 3949 6561 3949 6561 coupon939 0 1 rfl rfl k

theorem cell_6136_6561 (k : ℕ) : Options (6136+6561*k) := @directAt 6136 6561 6136 6561 coupon940 0 1 rfl rfl k

theorem cell_1762_2187 : ∀ k, Options (1762+2187*k) :=
  split (r:=1762) (m:=2187) cell_1762_6561 cell_3949_6561 cell_6136_6561

theorem cell_304_729 : ∀ k, Options (304+729*k) :=
  split (r:=304) (m:=729) cell_304_2187 cell_1033_2187 cell_1762_2187

theorem cell_547_2187 (k : ℕ) : Options (547+2187*k) := @directAt 547 2187 547 2187 coupon941 0 1 rfl rfl k

theorem cell_1276_2187 (k : ℕ) : Options (1276+2187*k) := @directAt 1276 2187 1276 2187 coupon942 0 1 rfl rfl k

theorem cell_2005_2187 (k : ℕ) : Options (2005+2187*k) := @directAt 2005 2187 2005 2187 coupon943 0 1 rfl rfl k

theorem cell_547_729 : ∀ k, Options (547+729*k) :=
  split (r:=547) (m:=729) cell_547_2187 cell_1276_2187 cell_2005_2187

theorem cell_61_243 : ∀ k, Options (61+243*k) :=
  split (r:=61) (m:=243) cell_61_729 cell_304_729 cell_547_729

theorem cell_142_729 (k : ℕ) : Options (142+729*k) := @signedAt 142 729 142 243 142 729 coupon944 coupon945 0 3 0 1 rfl rfl rfl rfl k

theorem cell_385_729 (k : ℕ) : Options (385+729*k) := @signedAt 385 729 142 243 385 729 coupon944 coupon946 1 3 0 1 rfl rfl rfl rfl k

theorem cell_628_2187 (k : ℕ) : Options (628+2187*k) := @directAt 628 2187 628 2187 coupon947 0 1 rfl rfl k

theorem cell_1357_2187 (k : ℕ) : Options (1357+2187*k) := @directAt 1357 2187 1357 2187 coupon948 0 1 rfl rfl k

theorem cell_2086_2187 (k : ℕ) : Options (2086+2187*k) := @directAt 2086 2187 2086 2187 coupon949 0 1 rfl rfl k

theorem cell_628_729 : ∀ k, Options (628+729*k) :=
  split (r:=628) (m:=729) cell_628_2187 cell_1357_2187 cell_2086_2187

theorem cell_142_243 : ∀ k, Options (142+243*k) :=
  split (r:=142) (m:=243) cell_142_729 cell_385_729 cell_628_729

theorem cell_223_243 (k : ℕ) : Options (223+243*k) := @directAt 223 243 223 243 coupon950 0 1 rfl rfl k

theorem cell_61_81 : ∀ k, Options (61+81*k) :=
  split (r:=61) (m:=81) cell_61_243 cell_142_243 cell_223_243

theorem cell_7_27 : ∀ k, Options (7+27*k) :=
  split (r:=7) (m:=27) cell_7_81 cell_34_81 cell_61_81

end CollatzConjecture.Row314Exact62Coupons
