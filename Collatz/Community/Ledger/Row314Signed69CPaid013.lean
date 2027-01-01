import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid013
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

private def w12_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (12,256) 8 false
  let g := ticket (12,256) 8 true
  .leaf ⟨41,(46820275703184143033,984770902183611232881),[f x5,g x22,g x23,g x4],[]⟩
theorem leaf12_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 12 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w12_256 12 256 (by decide +kernel)

private def w44_64 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (44,64) 6 false
  let g := ticket (44,64) 6 true
  .leaf ⟨39,(226555517968180729523,328256967394537077627),[f x5,g x4],[]⟩
theorem leaf44_64 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 44 64 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w44_64 44 64 (by decide +kernel)

private def w76_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (76,128) 7 false
  let g := ticket (76,128) 7 true
  .leaf ⟨40,(65114000277574878056,109418989131512359209),[f x5,g x6],[]⟩
theorem leaf76_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 76 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w76_128 76 128 (by decide +kernel)

private def w140_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (140,256) 8 false
  let g := ticket (140,256) 8 true
  .leaf ⟨41,(179735242264996586491,328256967394537077627),[f x5,g x24,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf140_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 140 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w140_256 140 256 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 12 32 :=
  halves 12 32 (halves 12 64 (halves 12 128 (leaf12_256 iv bk) (leaf140_256 iv bk)) (leaf76_128 iv bk)) (leaf44_64 iv bk)

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid013
