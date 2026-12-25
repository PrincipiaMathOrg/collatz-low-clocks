import Collatz.Community.Ledger.Row314B02OddPaths
import Collatz.Community.Ledger.Row314Common34F29
import Collatz.Community.Ledger.Row314Exact30ComplementWallet030
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor007

namespace CollatzConjecture.Row314B02H11Incidence6
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def buyer : Line := (83013080691691666,493024690386763776)

theorem funded {P : ℕ → Prop} (inv : Inv P) : Rel P buyer buyer (upper buyer) := by
  have n0_0 := ordinary inv buyer buyer (8424066322469875,50031545098999707) 35 (by decide +kernel)
  have e0_0 := purchased inv buyer (144906105394,73383542784) (47393376863221,281474976710656) (497432692275523632350,2954312706550833698643) (8424066322469875,50031545098999707) 73
    CollatzConjecture.Row314Exact30ComplementWallets.ray737 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n0_1 := chain n0_0 (flip e0_0)
  have e0_1 := purchased inv buyer (37674436402,38654705664) (47393376863222,281474976710656) (8424066322469884,50031545098999707) (497432692275523632350,2954312706550833698643) 80
    CollatzConjecture.Row314Shared54Coupons.wallet3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n0_2 := chain n0_1 (flip e0_1)
  have e0_2 := purchased inv buyer (22383350578,38654705664) (2221564540463,13194139533312) (312002456387777,1853020188851841) (8424066322469884,50031545098999707) 74
    CollatzConjecture.Row314Shared54Coupons.wallet186 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n0_3 := chain n0_2 (flip e0_2)
  have e0_3 := purchased inv buyer (161613874,301989888) (319905293826755,1899956092796928) (8424066322469888,50031545098999707) (312002456387777,1853020188851841) 71
    CollatzConjecture.Row314Shared54Coupons.wallet28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n0_4 := chain n0_3 (flip e0_3)
  have n1_0 := ordinary inv buyer (upper buyer) (25272198967409626,150094635296999121) 35 (by decide +kernel)
  have e1_0 := purchased inv buyer (1876280905522,3710851743744) (21351101000949,126806761930752) (25272198967409626,150094635296999121) (682349372120059895,4052555153018976267) 68
    CollatzConjecture.Row314Common34Coupons.wallet931 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n1_1 := chain n1_0 e1_0
  have e1_1 := purchased inv buyer (11078111026,14495514624) (1214640412498460,7213895789838336) (2808022107489961,16677181699666569) (682349372120059895,4052555153018976267) 69
    CollatzConjecture.Row314Shared54Coupons.wallet20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n1_2 := chain n1_1 (flip e1_1)
  have e1_2 := purchased inv buyer (18347083570,38654705664) (13329387242781,79164837199872) (8424066322469888,50031545098999707) (2808022107489961,16677181699666569) 75
    CollatzConjecture.Row314Shared54Coupons.wallet38 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n1_3 := chain n1_2 (flip e1_2)
  exact chain n0_4 (flip n1_3)

theorem at_price (j : ℕ) {P : ℕ → Prop} (inv : Inv P) (room : Room P buyer j) :
    ThreeLowPairRank.Q P (value buyer j) := by
  have h := funded inv j room
  rw [upper_value buyer (by decide +kernel)] at h
  exact h

#print axioms funded
#print axioms at_price
end CollatzConjecture.Row314B02H11Incidence6
