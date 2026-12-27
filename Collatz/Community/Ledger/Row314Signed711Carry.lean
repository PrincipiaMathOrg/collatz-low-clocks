import Collatz.Community.Ledger.Row314Signed711Stock
import Collatz.Community.Ledger.Row314Signed711Paid00
import Collatz.Community.Ledger.Row314Signed711Paid01
import Collatz.Community.Ledger.Row314Signed711Paid02
import Collatz.Community.Ledger.Row314Signed711Paid03
import Collatz.Community.Ledger.Row314Signed711Paid04
import Collatz.Community.Ledger.Row314Signed711Paid05
import Collatz.Community.Ledger.Row314Signed711Paid06
import Collatz.Community.Ledger.Row314Signed711Paid07
import Collatz.Community.Ledger.Row314Signed711Paid08
import Collatz.Community.Ledger.Row314Signed711Paid09
import Collatz.Community.Ledger.Row314Signed711Paid10
import Collatz.Community.Ledger.Row314Signed711Paid11
import Collatz.Community.Ledger.Row314Signed711Paid12
import Collatz.Community.Ledger.Row314Signed711Paid13
import Collatz.Community.Ledger.Row314Signed711Paid14
import Collatz.Community.Ledger.Row314Signed711Paid15
import Collatz.Community.Ledger.Row314Signed711Paid16
import Collatz.Community.Ledger.Row314Signed711Paid17
import Collatz.Community.Ledger.Row314Signed711Paid18
import Collatz.Community.Ledger.Row314Signed711Paid19
import Collatz.Community.Ledger.Row314Signed711Paid20
import Collatz.Community.Ledger.Row314Signed711Paid21

namespace CollatzConjecture.Row314Signed711Carry
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

open Row314Signed711PaidCore

theorem all_funded {P : ℕ → Prop} (iv : Inv P) : Covers (Goal P) 0 1 :=
  halves 0 1 (halves 0 2 (halves 0 4 (halves 0 8 (halves 0 16 (Row314Signed711Paid00.cover iv Row314Signed711Stock.registry) (Row314Signed711Paid01.cover iv Row314Signed711Stock.registry)) (halves 8 16 (halves 8 32 (Row314Signed711Paid02.cover iv Row314Signed711Stock.registry) (halves 40 64 (Row314Signed711Paid03.cover iv Row314Signed711Stock.registry) (Row314Signed711Paid04.cover iv Row314Signed711Stock.registry))) (Row314Signed711Paid05.cover iv Row314Signed711Stock.registry))) (halves 4 8 (halves 4 16 (halves 4 32 (Row314Signed711Paid06.cover iv Row314Signed711Stock.registry) (halves 36 64 (Row314Signed711Paid07.cover iv Row314Signed711Stock.registry) (Row314Signed711Paid08.cover iv Row314Signed711Stock.registry))) (Row314Signed711Paid09.cover iv Row314Signed711Stock.registry)) (halves 12 16 (Row314Signed711Paid10.cover iv Row314Signed711Stock.registry) (Row314Signed711Paid11.cover iv Row314Signed711Stock.registry)))) (halves 2 4 (halves 2 8 (halves 2 16 (Row314Signed711Paid12.cover iv Row314Signed711Stock.registry) (halves 18 32 (Row314Signed711Paid13.cover iv Row314Signed711Stock.registry) (Row314Signed711Paid14.cover iv Row314Signed711Stock.registry))) (Row314Signed711Paid15.cover iv Row314Signed711Stock.registry)) (halves 6 8 (halves 6 16 (Row314Signed711Paid16.cover iv Row314Signed711Stock.registry) (halves 22 32 (halves 22 64 (Row314Signed711Paid17.cover iv Row314Signed711Stock.registry) (Row314Signed711Paid18.cover iv Row314Signed711Stock.registry)) (Row314Signed711Paid19.cover iv Row314Signed711Stock.registry))) (Row314Signed711Paid20.cover iv Row314Signed711Stock.registry)))) (Row314Signed711Paid21.cover iv Row314Signed711Stock.registry)

theorem priced (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (price : old (face j) = K * 2^30 * face j) (below : Below old P (face j)) : Q P (face j) := by
  have atj : Goal P j := by simpa only [Nat.one_mul,Nat.zero_add] using all_funded iv j
  have hp : old (face j) = K * (2^30 * face j) := by simpa only [Nat.mul_assoc] using price
  exact atj hp below

#print axioms all_funded
#print axioms priced
end CollatzConjecture.Row314Signed711Carry
