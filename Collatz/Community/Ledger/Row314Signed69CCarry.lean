import Collatz.Community.Ledger.Row314Signed69CStock
import Collatz.Community.Ledger.Row314Signed69CPaid000
import Collatz.Community.Ledger.Row314Signed69CPaid001
import Collatz.Community.Ledger.Row314Signed69CPaid002
import Collatz.Community.Ledger.Row314Signed69CPaid003
import Collatz.Community.Ledger.Row314Signed69CPaid004
import Collatz.Community.Ledger.Row314Signed69CPaid005
import Collatz.Community.Ledger.Row314Signed69CPaid006
import Collatz.Community.Ledger.Row314Signed69CPaid007
import Collatz.Community.Ledger.Row314Signed69CPaid008
import Collatz.Community.Ledger.Row314Signed69CPaid009
import Collatz.Community.Ledger.Row314Signed69CPaid010
import Collatz.Community.Ledger.Row314Signed69CPaid011
import Collatz.Community.Ledger.Row314Signed69CPaid012
import Collatz.Community.Ledger.Row314Signed69CPaid013
import Collatz.Community.Ledger.Row314Signed69CPaid014
import Collatz.Community.Ledger.Row314Signed69CPaid015
import Collatz.Community.Ledger.Row314Signed69CPaid016
import Collatz.Community.Ledger.Row314Signed69CPaid017
import Collatz.Community.Ledger.Row314Signed69CPaid018
import Collatz.Community.Ledger.Row314Signed69CPaid019
import Collatz.Community.Ledger.Row314Signed69CPaid020
import Collatz.Community.Ledger.Row314Signed69CPaid021
import Collatz.Community.Ledger.Row314Signed69CPaid022
import Collatz.Community.Ledger.Row314Signed69CPaid023
import Collatz.Community.Ledger.Row314Signed69CPaid024
import Collatz.Community.Ledger.Row314Signed69CPaid025
import Collatz.Community.Ledger.Row314Signed69CPaid026
import Collatz.Community.Ledger.Row314Signed69CPaid027
import Collatz.Community.Ledger.Row314Signed69CPaid028
import Collatz.Community.Ledger.Row314Signed69CPaid029
import Collatz.Community.Ledger.Row314Signed69CPaid030
import Collatz.Community.Ledger.Row314Signed69CPaid031
import Collatz.Community.Ledger.Row314Signed69CPaid032
import Collatz.Community.Ledger.Row314Signed69CPaid033
import Collatz.Community.Ledger.Row314Signed69CPaid034
import Collatz.Community.Ledger.Row314Signed69CPaid035
import Collatz.Community.Ledger.Row314Signed69CPaid036
import Collatz.Community.Ledger.Row314Signed69CPaid037
import Collatz.Community.Ledger.Row314Signed69CPaid038
import Collatz.Community.Ledger.Row314Signed69CPaid039
import Collatz.Community.Ledger.Row314Signed69CPaid040
import Collatz.Community.Ledger.Row314Signed69CPaid041
import Collatz.Community.Ledger.Row314Signed69CPaid042
import Collatz.Community.Ledger.Row314Signed69CPaid043
import Collatz.Community.Ledger.Row314Signed69CPaid044
import Collatz.Community.Ledger.Row314Signed69CPaid045
import Collatz.Community.Ledger.Row314Signed69CPaid046
import Collatz.Community.Ledger.Row314Signed69CPaid047
import Collatz.Community.Ledger.Row314Signed69CPaid048
import Collatz.Community.Ledger.Row314Signed69CPaid049
import Collatz.Community.Ledger.Row314Signed69CPaid050
import Collatz.Community.Ledger.Row314Signed69CPaid051
import Collatz.Community.Ledger.Row314Signed69CPaid052
import Collatz.Community.Ledger.Row314Signed69CPaid053
import Collatz.Community.Ledger.Row314Signed69CPaid054
import Collatz.Community.Ledger.Row314Signed69CPaid055
import Collatz.Community.Ledger.Row314Signed69CPaid056
import Collatz.Community.Ledger.Row314Signed69CPaid057
import Collatz.Community.Ledger.Row314Signed69CPaid058
import Collatz.Community.Ledger.Row314Signed69CPaid059

namespace CollatzConjecture.Row314Signed69CCarry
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
open Row314Signed69CPaidCore

theorem all_funded {P : ℕ → Prop} (iv : Inv P) : Covers (Required P buyer) 0 1 :=
  halves 0 1 (halves 0 2 (halves 0 4 (halves 0 8 (halves 0 16 (halves 0 32 (Row314Signed69CPaid000.cover iv Row314Signed69CStock.registry) (halves 32 64 (halves 32 128 (Row314Signed69CPaid001.cover iv Row314Signed69CStock.registry) (halves 160 256 (halves 160 512 (Row314Signed69CPaid002.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid003.cover iv Row314Signed69CStock.registry)) (Row314Signed69CPaid004.cover iv Row314Signed69CStock.registry))) (Row314Signed69CPaid005.cover iv Row314Signed69CStock.registry))) (halves 16 32 (halves 16 64 (Row314Signed69CPaid006.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid007.cover iv Row314Signed69CStock.registry)) (Row314Signed69CPaid008.cover iv Row314Signed69CStock.registry))) (Row314Signed69CPaid009.cover iv Row314Signed69CStock.registry)) (halves 4 8 (halves 4 16 (halves 4 32 (Row314Signed69CPaid010.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid011.cover iv Row314Signed69CStock.registry)) (Row314Signed69CPaid012.cover iv Row314Signed69CStock.registry)) (halves 12 16 (Row314Signed69CPaid013.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid014.cover iv Row314Signed69CStock.registry)))) (halves 2 4 (Row314Signed69CPaid015.cover iv Row314Signed69CStock.registry) (halves 6 8 (Row314Signed69CPaid016.cover iv Row314Signed69CStock.registry) (halves 14 16 (halves 14 32 (halves 14 64 (Row314Signed69CPaid017.cover iv Row314Signed69CStock.registry) (halves 78 128 (Row314Signed69CPaid018.cover iv Row314Signed69CStock.registry) (halves 206 256 (Row314Signed69CPaid019.cover iv Row314Signed69CStock.registry) (halves 462 512 (Row314Signed69CPaid020.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid021.cover iv Row314Signed69CStock.registry))))) (halves 46 64 (halves 46 128 (Row314Signed69CPaid022.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid023.cover iv Row314Signed69CStock.registry)) (halves 110 128 (halves 110 256 (halves 110 512 (halves 110 1024 (Row314Signed69CPaid024.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid025.cover iv Row314Signed69CStock.registry)) (Row314Signed69CPaid026.cover iv Row314Signed69CStock.registry)) (Row314Signed69CPaid027.cover iv Row314Signed69CStock.registry)) (halves 238 256 (Row314Signed69CPaid028.cover iv Row314Signed69CStock.registry) (halves 494 512 (halves 494 1024 (Row314Signed69CPaid029.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid030.cover iv Row314Signed69CStock.registry)) (Row314Signed69CPaid031.cover iv Row314Signed69CStock.registry)))))) (Row314Signed69CPaid032.cover iv Row314Signed69CStock.registry))))) (halves 1 2 (halves 1 4 (Row314Signed69CPaid033.cover iv Row314Signed69CStock.registry) (halves 5 8 (halves 5 16 (Row314Signed69CPaid034.cover iv Row314Signed69CStock.registry) (halves 21 32 (halves 21 64 (halves 21 128 (Row314Signed69CPaid035.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid036.cover iv Row314Signed69CStock.registry)) (Row314Signed69CPaid037.cover iv Row314Signed69CStock.registry)) (Row314Signed69CPaid038.cover iv Row314Signed69CStock.registry))) (halves 13 16 (Row314Signed69CPaid039.cover iv Row314Signed69CStock.registry) (halves 29 32 (Row314Signed69CPaid040.cover iv Row314Signed69CStock.registry) (halves 61 64 (halves 61 128 (Row314Signed69CPaid041.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid042.cover iv Row314Signed69CStock.registry)) (Row314Signed69CPaid043.cover iv Row314Signed69CStock.registry)))))) (halves 3 4 (halves 3 8 (halves 3 16 (halves 3 32 (halves 3 64 (Row314Signed69CPaid044.cover iv Row314Signed69CStock.registry) (halves 67 128 (Row314Signed69CPaid045.cover iv Row314Signed69CStock.registry) (halves 195 256 (Row314Signed69CPaid046.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid047.cover iv Row314Signed69CStock.registry)))) (Row314Signed69CPaid048.cover iv Row314Signed69CStock.registry)) (Row314Signed69CPaid049.cover iv Row314Signed69CStock.registry)) (Row314Signed69CPaid050.cover iv Row314Signed69CStock.registry)) (halves 7 8 (Row314Signed69CPaid051.cover iv Row314Signed69CStock.registry) (halves 15 16 (halves 15 32 (halves 15 64 (halves 15 128 (Row314Signed69CPaid052.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid053.cover iv Row314Signed69CStock.registry)) (Row314Signed69CPaid054.cover iv Row314Signed69CStock.registry)) (halves 47 64 (Row314Signed69CPaid055.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid056.cover iv Row314Signed69CStock.registry))) (halves 31 32 (Row314Signed69CPaid057.cover iv Row314Signed69CStock.registry) (halves 63 64 (Row314Signed69CPaid058.cover iv Row314Signed69CStock.registry) (Row314Signed69CPaid059.cover iv Row314Signed69CStock.registry)))))))

theorem priced (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (price : old (face j) = K * 2^30 * face j) (below : Below old P (face j)) : Q P (face j) := by
  have a : Required P buyer j := by simpa only [Nat.one_mul,Nat.zero_add] using all_funded iv j
  have hp : old (face j) = K * (2^30 * face j) := by simpa only [Nat.mul_assoc] using price
  exact a ⟨hp,below⟩

#print axioms all_funded
#print axioms priced
end CollatzConjecture.Row314Signed69CCarry
