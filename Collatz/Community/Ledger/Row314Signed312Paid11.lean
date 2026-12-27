import Collatz.Community.Ledger.Row314Signed312PaidCore

namespace CollatzConjecture.Row314Signed312Paid11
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

private abbrev b11_16 : Line := comp buyer (11,16)
theorem leaf11_16 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 11 16 := by
  have left := ordinary iv b11_16 b11_16 (2825561653676172148,4052555153018976267) 30 (by decide +kernel)
  have right := ordinary iv b11_16 (upper b11_16) (34883477205878666,50031545098999707) 30 (by decide +kernel)
  have e0 := buy iv bk b11_16 .w9 (147189526847748,211106232532992) (2825561653676172148,4052555153018976267) (3875941911764297,5559060566555523) 73 (by decide +kernel)
  have e1 := buy iv bk b11_16 .w18 (2299836356996,3298534883328) (3875941911764297,5559060566555523) (34883477205878666,50031545098999707) 72 (by decide +kernel)
  exact closeCarryLeaf 11 16 (chain left (chain e0 (chain e1 (flip right))))

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 11 16 :=
  leaf11_16 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed312Paid11
