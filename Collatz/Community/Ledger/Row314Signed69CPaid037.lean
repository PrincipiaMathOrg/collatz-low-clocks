import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid037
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

private def w85_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (85,128) 7 false
  let g := ticket (85,128) 7 true
  .leaf ⟨40,(1965803119673877201937,2954312706550833698643),[g x0,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf85_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 85 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w85_128 85 128 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 85 128 :=
  leaf85_128 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid037
