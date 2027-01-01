import Collatz.Community.Ledger.Row314Signed69FStock
import Collatz.Community.Ledger.Row314Signed69FPaid000

namespace CollatzConjecture.Row314Signed69FCarry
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
open Row314Signed69FPaidCore

theorem all_funded {P : ℕ → Prop} (iv : Inv P) : Covers (Required P buyer) 0 1 :=
  Row314Signed69FPaid000.cover iv Row314Signed69FStock.registry

theorem priced (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (price : old (face j) = K * 2^30 * face j) (below : Below old P (face j)) : Q P (face j) := by
  have a : Required P buyer j := by simpa only [Nat.one_mul,Nat.zero_add] using all_funded iv j
  have hp : old (face j) = K * (2^30 * face j) := by simpa only [Nat.mul_assoc] using price
  exact a ⟨hp,below⟩

#print axioms all_funded
#print axioms priced
end CollatzConjecture.Row314Signed69FCarry
