import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid043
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
open Row314Signed69COffers

private def w125_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (125,128) 7 false
  let g := ticket (125,128) 7 true
  .leaf ⟨40,(321002871163445859196,328256967394537077627),[f x11,g x12,f x1,g x2,g x3,g x4],[]⟩
theorem leaf125_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 125 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w125_128 125 128 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 125 128 :=
  leaf125_128 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid043
