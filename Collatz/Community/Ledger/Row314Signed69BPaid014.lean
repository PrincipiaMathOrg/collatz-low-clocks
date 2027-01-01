import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid014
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
open Row314Signed69BOffers

private def w18_32 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (18,32) 5 false
  let g := ticket (18,32) 5 true
  .leaf ⟨33,(85652102923774940,150094635296999121),[f x12,f x13,g x14,f x15,g x16,g x17,g x18,f x19,g x20,f x21,f x22,g x23,g x24,g x25],[]⟩
theorem leaf18_32 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 18 32 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w18_32 18 32 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 18 32 :=
  leaf18_32 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid014
