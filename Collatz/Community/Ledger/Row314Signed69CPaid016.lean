import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid016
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

private def w6_16 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6,16) 4 false
  let g := ticket (6,16) 4 true
  .leaf ⟨37,(4689324974470272545,12157665459056928801),[f x5,g x6],[]⟩
theorem leaf6_16 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6 16 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6_16 6 16 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6 16 :=
  leaf6_16 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid016
