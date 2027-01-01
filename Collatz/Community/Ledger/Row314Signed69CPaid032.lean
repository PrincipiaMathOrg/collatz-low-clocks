import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid032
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

private def w30_32 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (30,32) 5 false
  let g := ticket (30,32) 5 true
  .leaf ⟨38,(34388734744583498620,36472996377170786403),[f x1,g x2,g x3,g x4],[]⟩
theorem leaf30_32 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 30 32 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w30_32 30 32 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 30 32 :=
  leaf30_32 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid032
