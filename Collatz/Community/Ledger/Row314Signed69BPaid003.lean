import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid003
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

private def w16_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (16,256) 8 false
  let g := ticket (16,256) 8 true
  .leaf ⟨36,(9533898527214062,150094635296999121),[g x48,f x203,g x204,f x348,g x232,f x89,g x5,g x6,g x7,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,f x33,f x10,g x11],[]⟩
theorem leaf16_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 16 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w16_256 16 256 (by decide +kernel)

private def w80_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (80,128) 7 false
  let g := ticket (80,128) 7 true
  .leaf ⟨35,(282345344108783054,450283905890997363),[g x0,g x1,f x70,f x71,f x72,g x73,g x8,f x33,f x10,g x11],[]⟩
theorem leaf80_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 80 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w80_128 80 128 (by decide +kernel)

private def w144_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (144,512) 9 false
  let g := ticket (144,512) 9 true
  .leaf ⟨37,(126871824263570434,450283905890997363),[g x0,g x1,f x70,g x130,g x129,g x128,g x5,g x6,g x7,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,f x33,f x10,g x11],[]⟩
theorem leaf144_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 144 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w144_512 144 512 (by decide +kernel)

private def w400_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (400,512) 9 false
  let g := ticket (400,512) 9 true
  .leaf ⟨37,(1056041331627207347,1350851717672992089),[g x0,g x1,f x70,g x130,g x129,g x128,f x2,g x24,g x25,f x33,f x10,g x11],[]⟩
theorem leaf400_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 400 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w400_512 400 512 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 16 64 :=
  halves 16 64 (halves 16 128 (leaf16_256 iv bk) (halves 144 256 (leaf144_512 iv bk) (leaf400_512 iv bk))) (leaf80_128 iv bk)

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid003
