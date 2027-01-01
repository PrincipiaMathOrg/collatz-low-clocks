import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid056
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

private def w34_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (34,256) 8 false
  let g := ticket (34,256) 8 true
  .leaf ⟨36,(20002523767751612,150094635296999121),[f x3,g x93,f x92,f x60,g x59,g x58,f x65,g x66,f x130,g x131,f x37,g x36,f x55,f x56,g x57,f x101,g x102,g x103,f x120,g x121],[]⟩
theorem leaf34_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 34 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w34_256 34 256 (by decide +kernel)

private def w162_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (162,1024) 10 false
  let g := ticket (162,1024) 10 true
  .leaf ⟨38,(7920820118020931,50031545098999707),[g x29,f x21,f x22,f x23,g x24],[]⟩
theorem leaf162_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 162 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w162_1024 162 1024 (by decide +kernel)

private def w418_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (418,1024) 10 false
  let g := ticket (418,1024) 10 true
  .leaf ⟨38,(183858357534937721,450283905890997363),[g x29,f x21,f x22,f x23,g x24,f x120,g x121],[]⟩
theorem leaf418_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 418 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w418_1024 418 1024 (by decide +kernel)

private def w674_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (674,2048) 11 false
  let g := ticket (674,2048) 11 true
  .leaf ⟨39,(49404889001281177,150094635296999121),[g x29,f x21,f x22,f x23,g x24,f x209,f x208,f x388,f x389,f x203,g x202,g x56,g x55,f x36,g x37,f x238,f x120,g x121],[]⟩
theorem leaf674_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 674 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w674_2048 674 2048 (by decide +kernel)

private def w930_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (930,2048) 11 false
  let g := ticket (930,2048) 11 true
  .leaf ⟨39,(68166718413406067,150094635296999121),[g x29,f x21,f x22,f x23,g x24],[]⟩
theorem leaf930_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 930 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w930_2048 930 2048 (by decide +kernel)

private def w1698_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1698,2048) 11 false
  let g := ticket (1698,2048) 11 true
  .leaf ⟨39,(373356619949342213,450283905890997363),[g x29,f x21,f x22,f x23,g x24,f x209,f x208,f x388,f x389,f x203,g x202,g x57,f x120,g x121],[]⟩
theorem leaf1698_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1698 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1698_2048 1698 2048 (by decide +kernel)

private def w1954_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1954,2048) 11 false
  let g := ticket (1954,2048) 11 true
  .leaf ⟨39,(429642108185716883,450283905890997363),[f x3,g x93,f x92,f x76,g x75,f x127,g x126,f x125,f x124,f x5,g x706,f x1132,f x898,g x1051,g x1096,f x1133,f x192,g x193,g x56,g x55,f x36,g x37,f x238,g x83],[]⟩
theorem leaf1954_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1954 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1954_2048 1954 2048 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 34 128 :=
  halves 34 128 (leaf34_256 iv bk) (halves 162 256 (halves 162 512 (leaf162_1024 iv bk) (halves 674 1024 (leaf674_2048 iv bk) (leaf1698_2048 iv bk))) (halves 418 512 (leaf418_1024 iv bk) (halves 930 1024 (leaf930_2048 iv bk) (leaf1954_2048 iv bk))))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid056
