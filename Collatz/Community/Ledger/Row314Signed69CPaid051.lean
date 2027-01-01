import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid051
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

private def w7_16 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7,16) 4 false
  let g := ticket (7,16) 4 true
  .leaf ⟨37,(5449179065661330595,12157665459056928801),[g x0,f x1,g x2,g x3,g x4],[]⟩
theorem leaf7_16 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7 16 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7_16 7 16 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7 16 :=
  leaf7_16 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid051
