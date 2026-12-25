import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants03
import Collatz.Community.Ledger.Row314Exact62Grants04
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_12_81 (k : ℕ) : Options (12+81*k) := @directAt 12 81 12 81 coupon151 0 1 rfl rfl k

theorem cell_39_243 (k : ℕ) : Options (39+243*k) := @directAt 39 243 39 243 coupon153 0 1 rfl rfl k

theorem cell_120_2187 (k : ℕ) : Options (120+2187*k) := @signedAt 120 2187 39 81 120 2187 coupon152 coupon154 1 27 0 1 rfl rfl rfl rfl k

theorem cell_849_6561 (k : ℕ) : Options (849+6561*k) := @directAt 849 6561 849 6561 coupon155 0 1 rfl rfl k

theorem cell_3036_6561 (k : ℕ) : Options (3036+6561*k) := @directAt 3036 6561 3036 6561 coupon156 0 1 rfl rfl k

theorem cell_5223_6561 (k : ℕ) : Options (5223+6561*k) := @directAt 5223 6561 5223 6561 coupon157 0 1 rfl rfl k

theorem cell_849_2187 : ∀ k, Options (849+2187*k) :=
  split (r:=849) (m:=2187) cell_849_6561 cell_3036_6561 cell_5223_6561

theorem cell_1578_2187 (k : ℕ) : Options (1578+2187*k) := @signedAt 1578 2187 39 81 1578 2187 coupon152 coupon158 19 27 0 1 rfl rfl rfl rfl k

theorem cell_120_729 : ∀ k, Options (120+729*k) :=
  split (r:=120) (m:=729) cell_120_2187 cell_849_2187 cell_1578_2187

theorem cell_363_6561 (k : ℕ) : Options (363+6561*k) := @signedAt 363 6561 39 81 363 6561 coupon152 coupon159 4 81 0 1 rfl rfl rfl rfl k

theorem cell_2550_19683 (k : ℕ) : Options (2550+19683*k) := @signedAt 2550 19683 39 81 2550 19683 coupon152 coupon160 31 243 0 1 rfl rfl rfl rfl k

theorem cell_9111_19683 (k : ℕ) : Options (9111+19683*k) := @signedAt 9111 19683 39 81 9111 19683 coupon152 coupon161 112 243 0 1 rfl rfl rfl rfl k

theorem cell_15672_19683 (k : ℕ) : Options (15672+19683*k) := @directAt 15672 19683 15672 19683 coupon162 0 1 rfl rfl k

theorem cell_2550_6561 : ∀ k, Options (2550+6561*k) :=
  split (r:=2550) (m:=6561) cell_2550_19683 cell_9111_19683 cell_15672_19683

theorem cell_4737_19683 (k : ℕ) : Options (4737+19683*k) := @directAt 4737 19683 4737 19683 coupon163 0 1 rfl rfl k

theorem cell_11298_19683 (k : ℕ) : Options (11298+19683*k) := @signedAt 11298 19683 39 81 11298 19683 coupon152 coupon164 139 243 0 1 rfl rfl rfl rfl k

theorem cell_17859_19683 (k : ℕ) : Options (17859+19683*k) := @directAt 17859 19683 17859 19683 coupon165 0 1 rfl rfl k

theorem cell_4737_6561 : ∀ k, Options (4737+6561*k) :=
  split (r:=4737) (m:=6561) cell_4737_19683 cell_11298_19683 cell_17859_19683

theorem cell_363_2187 : ∀ k, Options (363+2187*k) :=
  split (r:=363) (m:=2187) cell_363_6561 cell_2550_6561 cell_4737_6561

theorem cell_1092_2187 (k : ℕ) : Options (1092+2187*k) := @directAt 1092 2187 1092 2187 coupon166 0 1 rfl rfl k

theorem cell_1821_2187 (k : ℕ) : Options (1821+2187*k) := @directAt 1821 2187 1821 2187 coupon167 0 1 rfl rfl k

theorem cell_363_729 : ∀ k, Options (363+729*k) :=
  split (r:=363) (m:=729) cell_363_2187 cell_1092_2187 cell_1821_2187

theorem cell_606_6561 (k : ℕ) : Options (606+6561*k) := @signedAt 606 6561 39 81 606 6561 coupon152 coupon168 7 81 0 1 rfl rfl rfl rfl k

theorem cell_2793_6561 (k : ℕ) : Options (2793+6561*k) := @directAt 2793 6561 2793 6561 coupon169 0 1 rfl rfl k

theorem cell_4980_6561 (k : ℕ) : Options (4980+6561*k) := @directAt 4980 6561 4980 6561 coupon170 0 1 rfl rfl k

theorem cell_606_2187 : ∀ k, Options (606+2187*k) :=
  split (r:=606) (m:=2187) cell_606_6561 cell_2793_6561 cell_4980_6561

theorem cell_1335_2187 (k : ℕ) : Options (1335+2187*k) := @signedAt 1335 2187 39 81 1335 2187 coupon152 coupon171 16 27 0 1 rfl rfl rfl rfl k

theorem cell_2064_6561 (k : ℕ) : Options (2064+6561*k) := @directAt 2064 6561 2064 6561 coupon172 0 1 rfl rfl k

theorem cell_4251_19683 (k : ℕ) : Options (4251+19683*k) := @directAt 4251 19683 4251 19683 coupon173 0 1 rfl rfl k

theorem cell_10812_19683 (k : ℕ) : Options (10812+19683*k) := @directAt 10812 19683 10812 19683 coupon174 0 1 rfl rfl k

theorem cell_17373_19683 (k : ℕ) : Options (17373+19683*k) := @directAt 17373 19683 17373 19683 coupon175 0 1 rfl rfl k

theorem cell_4251_6561 : ∀ k, Options (4251+6561*k) :=
  split (r:=4251) (m:=6561) cell_4251_19683 cell_10812_19683 cell_17373_19683

theorem cell_6438_6561 (k : ℕ) : Options (6438+6561*k) := @signedAt 6438 6561 39 81 6438 6561 coupon152 coupon176 79 81 0 1 rfl rfl rfl rfl k

theorem cell_2064_2187 : ∀ k, Options (2064+2187*k) :=
  split (r:=2064) (m:=2187) cell_2064_6561 cell_4251_6561 cell_6438_6561

theorem cell_606_729 : ∀ k, Options (606+729*k) :=
  split (r:=606) (m:=729) cell_606_2187 cell_1335_2187 cell_2064_2187

theorem cell_120_243 : ∀ k, Options (120+243*k) :=
  split (r:=120) (m:=243) cell_120_729 cell_363_729 cell_606_729

theorem cell_201_729 (k : ℕ) : Options (201+729*k) := @directAt 201 729 201 729 coupon177 0 1 rfl rfl k

theorem cell_444_729 (k : ℕ) : Options (444+729*k) := @directAt 444 729 444 729 coupon178 0 1 rfl rfl k

theorem cell_687_2187 (k : ℕ) : Options (687+2187*k) := @directAt 687 2187 687 2187 coupon179 0 1 rfl rfl k

theorem cell_1416_2187 (k : ℕ) : Options (1416+2187*k) := @directAt 1416 2187 1416 2187 coupon180 0 1 rfl rfl k

theorem cell_2145_2187 (k : ℕ) : Options (2145+2187*k) := @signedAt 2145 2187 39 81 2145 2187 coupon152 coupon181 26 27 0 1 rfl rfl rfl rfl k

theorem cell_687_729 : ∀ k, Options (687+729*k) :=
  split (r:=687) (m:=729) cell_687_2187 cell_1416_2187 cell_2145_2187

theorem cell_201_243 : ∀ k, Options (201+243*k) :=
  split (r:=201) (m:=243) cell_201_729 cell_444_729 cell_687_729

theorem cell_39_81 : ∀ k, Options (39+81*k) :=
  split (r:=39) (m:=81) cell_39_243 cell_120_243 cell_201_243

theorem cell_66_729 (k : ℕ) : Options (66+729*k) := @signedAt 66 729 66 243 66 729 coupon182 coupon183 0 3 0 1 rfl rfl rfl rfl k

theorem cell_309_729 (k : ℕ) : Options (309+729*k) := @directAt 309 729 309 729 coupon184 0 1 rfl rfl k

theorem cell_552_729 (k : ℕ) : Options (552+729*k) := @signedAt 552 729 66 243 552 729 coupon182 coupon185 2 3 0 1 rfl rfl rfl rfl k

theorem cell_66_243 : ∀ k, Options (66+243*k) :=
  split (r:=66) (m:=243) cell_66_729 cell_309_729 cell_552_729

theorem cell_147_729 (k : ℕ) : Options (147+729*k) := @directAt 147 729 147 729 coupon186 0 1 rfl rfl k

theorem cell_390_729 (k : ℕ) : Options (390+729*k) := @directAt 390 729 390 729 coupon187 0 1 rfl rfl k

theorem cell_633_729 (k : ℕ) : Options (633+729*k) := @directAt 633 729 633 729 coupon188 0 1 rfl rfl k

theorem cell_147_243 : ∀ k, Options (147+243*k) :=
  split (r:=147) (m:=243) cell_147_729 cell_390_729 cell_633_729

theorem cell_228_243 (k : ℕ) : Options (228+243*k) := @directAt 228 243 228 243 coupon189 0 1 rfl rfl k

theorem cell_66_81 : ∀ k, Options (66+81*k) :=
  split (r:=66) (m:=81) cell_66_243 cell_147_243 cell_228_243

theorem cell_12_27 : ∀ k, Options (12+27*k) :=
  split (r:=12) (m:=27) cell_12_81 cell_39_81 cell_66_81

end CollatzConjecture.Row314Exact62Coupons
