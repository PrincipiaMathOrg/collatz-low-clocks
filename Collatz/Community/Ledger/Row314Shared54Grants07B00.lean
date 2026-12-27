import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem grant4613 : Span 7 27 := by
  apply coupon (d:=(787195270002676163905053836890930,2920666982925840541048404185186304)) (h:=108) (fee:=1) (cross:=false)
  · intro k
    change stock (787195270002676163905053836890930 + 2920666982925840541048404185186304 * k) = 1 * (787195270002676163905053836890930 + 2920666982925840541048404185186304 * k)
    have addr : (787195270002676163905053836890930 + 2920666982925840541048404185186304 * k) = 22383350578 + 38654705664 * (20364797932889420226243 + 75557863725914323419136 * k) := by omega
    rw [addr]
    simpa only [Nat.one_mul] using wallet186 (20364797932889420226243 + 75557863725914323419136 * k)
  · decide +kernel

end CollatzConjecture.Row314Shared54Coupons
