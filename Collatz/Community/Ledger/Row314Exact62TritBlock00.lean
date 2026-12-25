import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants00
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_0_27 (k : ℕ) : Options (0+27*k) := @directAt 0 27 0 27 coupon0 0 1 rfl rfl k

end CollatzConjecture.Row314Exact62Coupons
