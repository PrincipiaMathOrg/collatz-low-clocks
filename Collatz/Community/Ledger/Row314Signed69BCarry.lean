import Collatz.Community.Ledger.Row314Signed69BStock
import Collatz.Community.Ledger.Row314Signed69BPaid000
import Collatz.Community.Ledger.Row314Signed69BPaid001
import Collatz.Community.Ledger.Row314Signed69BPaid002
import Collatz.Community.Ledger.Row314Signed69BPaid003
import Collatz.Community.Ledger.Row314Signed69BPaid004
import Collatz.Community.Ledger.Row314Signed69BPaid005
import Collatz.Community.Ledger.Row314Signed69BPaid006
import Collatz.Community.Ledger.Row314Signed69BPaid007
import Collatz.Community.Ledger.Row314Signed69BPaid008
import Collatz.Community.Ledger.Row314Signed69BPaid009
import Collatz.Community.Ledger.Row314Signed69BPaid010
import Collatz.Community.Ledger.Row314Signed69BPaid011
import Collatz.Community.Ledger.Row314Signed69BPaid012
import Collatz.Community.Ledger.Row314Signed69BPaid013
import Collatz.Community.Ledger.Row314Signed69BPaid014
import Collatz.Community.Ledger.Row314Signed69BPaid015
import Collatz.Community.Ledger.Row314Signed69BPaid016
import Collatz.Community.Ledger.Row314Signed69BPaid017
import Collatz.Community.Ledger.Row314Signed69BPaid018
import Collatz.Community.Ledger.Row314Signed69BPaid019
import Collatz.Community.Ledger.Row314Signed69BPaid020
import Collatz.Community.Ledger.Row314Signed69BPaid021
import Collatz.Community.Ledger.Row314Signed69BPaid022
import Collatz.Community.Ledger.Row314Signed69BPaid023
import Collatz.Community.Ledger.Row314Signed69BPaid024
import Collatz.Community.Ledger.Row314Signed69BPaid025
import Collatz.Community.Ledger.Row314Signed69BPaid026
import Collatz.Community.Ledger.Row314Signed69BPaid027
import Collatz.Community.Ledger.Row314Signed69BPaid028
import Collatz.Community.Ledger.Row314Signed69BPaid029
import Collatz.Community.Ledger.Row314Signed69BPaid030
import Collatz.Community.Ledger.Row314Signed69BPaid031
import Collatz.Community.Ledger.Row314Signed69BPaid032
import Collatz.Community.Ledger.Row314Signed69BPaid033
import Collatz.Community.Ledger.Row314Signed69BPaid034
import Collatz.Community.Ledger.Row314Signed69BPaid035
import Collatz.Community.Ledger.Row314Signed69BPaid036

namespace CollatzConjecture.Row314Signed69BCarry
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
open Row314RegisteredPathCover
set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000
open Row314Signed69BPaidCore

theorem all_funded {P : ℕ → Prop} (iv : Inv P) : Covers (Required P buyer) 0 1 :=
  halves 0 1 (halves 0 2 (halves 0 4 (halves 0 8 (halves 0 16 (halves 0 32 (halves 0 64 (Row314Signed69BPaid000.cover iv Row314Signed69BStock.registry) (Row314Signed69BPaid001.cover iv Row314Signed69BStock.registry)) (Row314Signed69BPaid002.cover iv Row314Signed69BStock.registry)) (halves 16 32 (Row314Signed69BPaid003.cover iv Row314Signed69BStock.registry) (Row314Signed69BPaid004.cover iv Row314Signed69BStock.registry))) (halves 8 16 (Row314Signed69BPaid005.cover iv Row314Signed69BStock.registry) (Row314Signed69BPaid006.cover iv Row314Signed69BStock.registry))) (halves 4 8 (halves 4 16 (halves 4 32 (halves 4 64 (Row314Signed69BPaid007.cover iv Row314Signed69BStock.registry) (Row314Signed69BPaid008.cover iv Row314Signed69BStock.registry)) (Row314Signed69BPaid009.cover iv Row314Signed69BStock.registry)) (Row314Signed69BPaid010.cover iv Row314Signed69BStock.registry)) (Row314Signed69BPaid011.cover iv Row314Signed69BStock.registry))) (halves 2 4 (halves 2 8 (halves 2 16 (halves 2 32 (Row314Signed69BPaid012.cover iv Row314Signed69BStock.registry) (Row314Signed69BPaid013.cover iv Row314Signed69BStock.registry)) (Row314Signed69BPaid014.cover iv Row314Signed69BStock.registry)) (halves 10 16 (Row314Signed69BPaid015.cover iv Row314Signed69BStock.registry) (Row314Signed69BPaid016.cover iv Row314Signed69BStock.registry))) (halves 6 8 (Row314Signed69BPaid017.cover iv Row314Signed69BStock.registry) (halves 14 16 (halves 14 32 (Row314Signed69BPaid018.cover iv Row314Signed69BStock.registry) (Row314Signed69BPaid019.cover iv Row314Signed69BStock.registry)) (halves 30 32 (Row314Signed69BPaid020.cover iv Row314Signed69BStock.registry) (halves 62 64 (Row314Signed69BPaid021.cover iv Row314Signed69BStock.registry) (Row314Signed69BPaid022.cover iv Row314Signed69BStock.registry))))))) (halves 1 2 (halves 1 4 (halves 1 8 (Row314Signed69BPaid023.cover iv Row314Signed69BStock.registry) (halves 9 16 (Row314Signed69BPaid024.cover iv Row314Signed69BStock.registry) (Row314Signed69BPaid025.cover iv Row314Signed69BStock.registry))) (halves 5 8 (Row314Signed69BPaid026.cover iv Row314Signed69BStock.registry) (halves 13 16 (Row314Signed69BPaid027.cover iv Row314Signed69BStock.registry) (Row314Signed69BPaid028.cover iv Row314Signed69BStock.registry)))) (halves 3 4 (halves 3 8 (Row314Signed69BPaid029.cover iv Row314Signed69BStock.registry) (Row314Signed69BPaid030.cover iv Row314Signed69BStock.registry)) (halves 7 8 (halves 7 16 (halves 7 32 (Row314Signed69BPaid031.cover iv Row314Signed69BStock.registry) (Row314Signed69BPaid032.cover iv Row314Signed69BStock.registry)) (Row314Signed69BPaid033.cover iv Row314Signed69BStock.registry)) (halves 15 16 (Row314Signed69BPaid034.cover iv Row314Signed69BStock.registry) (halves 31 32 (Row314Signed69BPaid035.cover iv Row314Signed69BStock.registry) (Row314Signed69BPaid036.cover iv Row314Signed69BStock.registry))))))

theorem priced (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (price : old (face j) = K * 2^30 * face j) (below : Below old P (face j)) : Q P (face j) := by
  have a : Required P buyer j := by simpa only [Nat.one_mul,Nat.zero_add] using all_funded iv j
  have hp : old (face j) = K * (2^30 * face j) := by simpa only [Nat.mul_assoc] using price
  exact a ⟨hp,below⟩

#print axioms all_funded
#print axioms priced
end CollatzConjecture.Row314Signed69BCarry
