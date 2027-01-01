import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants34
import Collatz.Community.Ledger.Row314Exact62Grants36
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_23_81 (k : ℕ) : Options (23+81*k) := @directAt 23 81 23 81 coupon1441 0 1 rfl rfl k

theorem cell_50_81 (k : ℕ) : Options (50+81*k) := @directAt 50 81 50 81 coupon1442 0 1 rfl rfl k

theorem cell_77_2187 (k : ℕ) : Options (77+2187*k) := @signedAt 77 2187 77 2187 5 9 coupon1443 coupon1374 0 1 8 243 rfl rfl rfl rfl k

theorem cell_806_6561 (k : ℕ) : Options (806+6561*k) := @directAt 806 6561 806 6561 coupon1444 0 1 rfl rfl k

theorem cell_2993_6561 (k : ℕ) : Options (2993+6561*k) := @directAt 2993 6561 2993 6561 coupon1445 0 1 rfl rfl k

theorem cell_5180_6561 (k : ℕ) : Options (5180+6561*k) := @directAt 5180 6561 5180 6561 coupon1446 0 1 rfl rfl k

theorem cell_806_2187 : ∀ k, Options (806+2187*k) :=
  split (r:=806) (m:=2187) cell_806_6561 cell_2993_6561 cell_5180_6561

theorem cell_1535_2187 (k : ℕ) : Options (1535+2187*k) := @directAt 1535 2187 1535 2187 coupon1447 0 1 rfl rfl k

theorem cell_77_729 : ∀ k, Options (77+729*k) :=
  split (r:=77) (m:=729) cell_77_2187 cell_806_2187 cell_1535_2187

theorem cell_320_729 (k : ℕ) : Options (320+729*k) := @directAt 320 729 320 729 coupon1448 0 1 rfl rfl k

theorem cell_563_729 (k : ℕ) : Options (563+729*k) := @directAt 563 729 563 729 coupon1449 0 1 rfl rfl k

theorem cell_77_243 : ∀ k, Options (77+243*k) :=
  split (r:=77) (m:=243) cell_77_729 cell_320_729 cell_563_729

theorem cell_158_243 (k : ℕ) : Options (158+243*k) := @directAt 158 243 158 243 coupon1450 0 1 rfl rfl k

theorem cell_239_243 (k : ℕ) : Options (239+243*k) := @directAt 239 243 239 243 coupon1451 0 1 rfl rfl k

theorem cell_77_81 : ∀ k, Options (77+81*k) :=
  split (r:=77) (m:=81) cell_77_243 cell_158_243 cell_239_243

theorem cell_23_27 : ∀ k, Options (23+27*k) :=
  split (r:=23) (m:=27) cell_23_81 cell_50_81 cell_77_81

end CollatzConjecture.Row314Exact62Coupons
