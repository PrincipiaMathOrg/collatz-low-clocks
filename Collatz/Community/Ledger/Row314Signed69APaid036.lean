import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid036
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

private def w164_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (164,512) 9 false
  let g := ticket (164,512) 9 true
  .leaf ⟨37,(1299003152685871193,4052555153018976267),[g x305,g x306,f x51,g x52,f x53,f x54,f x380,f x381,g x382,f x58,f x59,g x60,g x191,f x192,g x193,f x246,g x5,g x57,f x155,f x156,f x157],[]⟩
theorem leaf164_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 164 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w164_512 164 512 (by decide +kernel)

private def w420_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (420,1024) 10 false
  let g := ticket (420,1024) 10 true
  .leaf ⟨38,(554213454865893221,1350851717672992089),[f x71,g x72,g x57,f x155,f x156,f x157],[]⟩
theorem leaf420_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 420 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w420_1024 420 1024 (by decide +kernel)

private def w932_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (932,1024) 10 false
  let g := ticket (932,1024) 10 true
  .leaf ⟨38,(3688917941107167797,4052555153018976267),[f x71,g x72,f x73,f x784,f x127,f x126,f x125,f x124,f x123,g x122,f x58,f x59,g x60,f x30,g x31,f x32,g x804,f x56,g x57,f x155,f x156,f x157],[]⟩
theorem leaf932_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 932 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w932_1024 932 1024 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 164 256 :=
  halves 164 256 (leaf164_512 iv bk) (halves 420 512 (leaf420_1024 iv bk) (leaf932_1024 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid036
