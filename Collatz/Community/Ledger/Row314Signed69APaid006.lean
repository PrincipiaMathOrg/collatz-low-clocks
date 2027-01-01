import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid006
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

private def w224_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (224,512) 9 false
  let g := ticket (224,512) 9 true
  .leaf ⟨37,(591303986560094159,1350851717672992089),[g x48,f x49,g x50,f x51,g x52,f x53,f x368,f x369,f x370,g x118,g x56,f x371,f x372,g x373,f x34,g x33,g x32,f x31,g x30,f x14],[]⟩
theorem leaf224_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 224 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w224_512 224 512 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 224 512 :=
  leaf224_512 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed69APaid006
