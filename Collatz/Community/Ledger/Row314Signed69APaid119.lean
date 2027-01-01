import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid119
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

private def w31_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (31,256) 8 false
  let g := ticket (31,256) 8 true
  .leaf ⟨36,(2027066917818323,16677181699666569),[f x61,g x62,f x63,g x64,f x21,f x22,f x23,g x24,g x35,f x36,g x37],[]⟩
theorem leaf31_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 31 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w31_256 31 256 (by decide +kernel)

private def w63_64 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (63,64) 6 false
  let g := ticket (63,64) 6 true
  .leaf ⟨34,(16446858521106575,16677181699666569),[f x3,f x4,f x5,f x6,f x7,g x8],[]⟩
theorem leaf63_64 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 63 64 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w63_64 63 64 (by decide +kernel)

private def w95_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (95,128) 7 false
  let g := ticket (95,128) 7 true
  .leaf ⟨35,(12392724685469930,16677181699666569),[f x30,g x31,f x32,f x33,g x34,g x35,f x36,g x37],[]⟩
theorem leaf95_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 95 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w95_128 95 128 (by decide +kernel)

private def w159_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (159,512) 9 false
  let g := ticket (159,512) 9 true
  .leaf ⟨37,(5182828883825804,16677181699666569),[f x9,f x10,g x11,g x219,g x264,g x265,f x5,g x96,f x21,f x22,f x23,g x24,g x35,f x36,g x37],[]⟩
theorem leaf159_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 159 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w159_512 159 512 (by decide +kernel)

private def w415_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (415,512) 9 false
  let g := ticket (415,512) 9 true
  .leaf ⟨37,(4507139911219696,5559060566555523),[f x118,f x249,g x250,g x251,g x252,g x29,g x20,f x21,f x22,f x23,g x24,g x35,f x36,g x37],[]⟩
theorem leaf415_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 415 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w415_512 415 512 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 31 32 :=
  halves 31 32 (halves 31 64 (halves 31 128 (leaf31_256 iv bk) (halves 159 256 (leaf159_512 iv bk) (leaf415_512 iv bk))) (leaf95_128 iv bk)) (leaf63_64 iv bk)

#print axioms cover
end CollatzConjecture.Row314Signed69APaid119
