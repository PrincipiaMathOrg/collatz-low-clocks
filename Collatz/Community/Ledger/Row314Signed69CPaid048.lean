import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid048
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

private def w35_64 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (35,64) 6 false
  let g := ticket (35,64) 6 true
  .leaf ⟨39,(60131460642774650993,109418989131512359209),[g x0,f x1,g x2,g x3,g x4],[]⟩
theorem leaf35_64 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 35 64 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w35_64 35 64 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 35 64 :=
  leaf35_64 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid048
