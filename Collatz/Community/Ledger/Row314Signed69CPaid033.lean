import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid033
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

private def w1_8 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1,8) 3 false
  let g := ticket (1,8) 3 true
  .leaf ⟨36,(5340327111089893768,36472996377170786403),[g x0,f x1,g x2,g x3,g x4],[]⟩
theorem leaf1_8 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1 8 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1_8 1 8 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1 8 :=
  leaf1_8 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid033
