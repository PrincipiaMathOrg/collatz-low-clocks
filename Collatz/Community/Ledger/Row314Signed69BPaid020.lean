import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid020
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

private def w30_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (30,128) 7 false
  let g := ticket (30,128) 7 true
  .leaf ⟨35,(106453193370112208,450283905890997363),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x8,g x39,g x122,g x96,g x123,g x40],[]⟩
theorem leaf30_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 30 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w30_128 30 128 (by decide +kernel)

private def w94_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (94,256) 8 false
  let g := ticket (94,256) 8 true
  .leaf ⟨36,(1492178158420249004,4052555153018976267),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x8,f x54,g x293,f x55,g x166,f x137],[]⟩
theorem leaf94_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 94 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w94_256 94 256 (by decide +kernel)

private def w222_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (222,256) 8 false
  let g := ticket (222,256) 8 true
  .leaf ⟨36,(1172818578309912379,1350851717672992089),[f x42,f x43,f x44,g x165,f x55,g x166,f x137],[]⟩
theorem leaf222_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 222 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w222_256 222 256 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 30 64 :=
  halves 30 64 (leaf30_128 iv bk) (halves 94 128 (leaf94_256 iv bk) (leaf222_256 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid020
