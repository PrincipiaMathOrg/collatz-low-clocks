import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid095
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
open Row314Signed69APaidCore
open Row314Signed69AOffers

private def w13_64 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (13,64) 6 false
  let g := ticket (13,64) 6 true
  .leaf ⟨34,(3417810318242068,16677181699666569),[f x9,f x10,f x11,f x12,f x13,f x14,f x15,f x16,g x17,g x18],[]⟩
theorem leaf13_64 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 13 64 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w13_64 13 64 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 13 64 :=
  leaf13_64 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed69APaid095
