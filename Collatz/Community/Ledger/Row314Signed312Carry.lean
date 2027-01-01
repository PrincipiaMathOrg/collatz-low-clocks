import Collatz.Community.Ledger.Row314Signed312Stock
import Collatz.Community.Ledger.Row314Signed312Paid00
import Collatz.Community.Ledger.Row314Signed312Paid01
import Collatz.Community.Ledger.Row314Signed312Paid02
import Collatz.Community.Ledger.Row314Signed312Paid03
import Collatz.Community.Ledger.Row314Signed312Paid04
import Collatz.Community.Ledger.Row314Signed312Paid05
import Collatz.Community.Ledger.Row314Signed312Paid06
import Collatz.Community.Ledger.Row314Signed312Paid07
import Collatz.Community.Ledger.Row314Signed312Paid08
import Collatz.Community.Ledger.Row314Signed312Paid09
import Collatz.Community.Ledger.Row314Signed312Paid10
import Collatz.Community.Ledger.Row314Signed312Paid11
import Collatz.Community.Ledger.Row314Signed312Paid12
import Collatz.Community.Ledger.Row314Signed312Paid13
import Collatz.Community.Ledger.Row314Signed312Paid14
import Collatz.Community.Ledger.Row314Signed312Paid15

namespace CollatzConjecture.Row314Signed312Carry
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

open Row314Signed312PaidCore

theorem all_funded {P : ℕ → Prop} (iv : Inv P) : Covers (Goal P) 0 1 :=
  halves 0 1 (halves 0 2 (halves 0 4 (halves 0 8 (Row314Signed312Paid00.cover iv Row314Signed312Stock.registry) (Row314Signed312Paid08.cover iv Row314Signed312Stock.registry)) (halves 4 8 (Row314Signed312Paid04.cover iv Row314Signed312Stock.registry) (Row314Signed312Paid12.cover iv Row314Signed312Stock.registry))) (halves 2 4 (halves 2 8 (Row314Signed312Paid02.cover iv Row314Signed312Stock.registry) (Row314Signed312Paid10.cover iv Row314Signed312Stock.registry)) (halves 6 8 (Row314Signed312Paid06.cover iv Row314Signed312Stock.registry) (Row314Signed312Paid14.cover iv Row314Signed312Stock.registry)))) (halves 1 2 (halves 1 4 (halves 1 8 (Row314Signed312Paid01.cover iv Row314Signed312Stock.registry) (Row314Signed312Paid09.cover iv Row314Signed312Stock.registry)) (halves 5 8 (Row314Signed312Paid05.cover iv Row314Signed312Stock.registry) (Row314Signed312Paid13.cover iv Row314Signed312Stock.registry))) (halves 3 4 (halves 3 8 (Row314Signed312Paid03.cover iv Row314Signed312Stock.registry) (Row314Signed312Paid11.cover iv Row314Signed312Stock.registry)) (halves 7 8 (Row314Signed312Paid07.cover iv Row314Signed312Stock.registry) (Row314Signed312Paid15.cover iv Row314Signed312Stock.registry))))

theorem priced (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (price : old (face j) = K * 2^30 * face j) (below : Below old P (face j)) : Q P (face j) := by
  have atj : Goal P j := by simpa only [Nat.one_mul,Nat.zero_add] using all_funded iv j
  have hp : old (face j) = K * (2^30 * face j) := by simpa only [Nat.mul_assoc] using price
  exact atj hp below

#print axioms all_funded
#print axioms priced
end CollatzConjecture.Row314Signed312Carry
