import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid025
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

private def w25_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (25,256) 8 false
  let g := ticket (25,256) 8 true
  .leaf ⟨36,(44431989148122563,450283905890997363),[g x2,g x26,f x27,g x28,f x29,f x30,g x24,g x25,f x136],[]⟩
theorem leaf25_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 25 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w25_256 25 256 (by decide +kernel)

private def w57_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (57,256) 8 false
  let g := ticket (57,256) 8 true
  .leaf ⟨36,(33572492461499078,150094635296999121),[f x3,g x154,f x155,g x156,g x157,g x158,g x8],[]⟩
theorem leaf57_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 57 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w57_256 57 256 (by decide +kernel)

private def w89_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (89,512) 9 false
  let g := ticket (89,512) 9 true
  .leaf ⟨37,(706513345293923567,4052555153018976267),[g x2,g x26,f x27,g x28,g x24,g x25,f x136],[]⟩
theorem leaf89_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 89 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w89_512 89 512 (by decide +kernel)

private def w121_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (121,128) 7 false
  let g := ticket (121,128) 7 true
  .leaf ⟨35,(142192302571497716,150094635296999121),[f x3,g x5,g x6,g x7,f x41,g x8],[]⟩
theorem leaf121_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 121 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w121_128 121 128 (by decide +kernel)

private def w153_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (153,1024) 10 false
  let g := ticket (153,1024) 10 true
  .leaf ⟨38,(22464495174468437,150094635296999121),[g x2,g x151,f x756,g x757,g x758,f x759,f x760,g x761,g x762,f x564,f x563,f x763,g x562,f x75,f x76,f x77,f x89,g x8,f x264,g x263,g x792,g x748,g x261,g x260,f x793,g x794],[]⟩
theorem leaf153_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 153 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w153_1024 153 1024 (by decide +kernel)

private def w185_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (185,256) 8 false
  let g := ticket (185,256) 8 true
  .leaf ⟨36,(36206603369999546,50031545098999707),[g x2,f x160,f x161,g x162,g x163,g x164,g x8],[]⟩
theorem leaf185_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 185 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w185_256 185 256 (by decide +kernel)

private def w217_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (217,256) 8 false
  let g := ticket (217,256) 8 true
  .leaf ⟨36,(382144918566370585,450283905890997363),[f x181,g x156,g x157,g x158,f x182,g x24,g x25,g x58,f x10,g x11],[]⟩
theorem leaf217_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 217 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w217_256 217 256 (by decide +kernel)

private def w345_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (345,512) 9 false
  let g := ticket (345,512) 9 true
  .leaf ⟨37,(910930307267803900,1350851717672992089),[g x2,g x26,f x27,g x28,g x24,g x25,f x10,g x11],[]⟩
theorem leaf345_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 345 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w345_512 345 512 (by decide +kernel)

private def w409_1024 : Row314RegisteredPathCover.Tree Slot :=
  let g := ticket (409,1024) 10 true
  .leaf ⟨38,(179964461996154652,450283905890997363),[g x2,g x24,g x25,g x55],[]⟩
theorem leaf409_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 409 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w409_1024 409 1024 (by decide +kernel)

private def w665_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (665,1024) 10 false
  let g := ticket (665,1024) 10 true
  .leaf ⟨38,(292535438468903993,450283905890997363),[g x2,g x151,f x756,g x757,g x758,f x759,f x760,g x761,g x762,f x564,f x563,f x763,g x562,f x75,f x76,f x77,f x89,g x8,f x720,g x764],[]⟩
theorem leaf665_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 665 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w665_1024 665 1024 (by decide +kernel)

private def w921_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (921,2048) 11 false
  let g := ticket (921,2048) 11 true
  .leaf ⟨39,(1822978867237440002,4052555153018976267),[g x2,f x37,f x38,g x39,g x40],[]⟩
theorem leaf921_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 921 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w921_2048 921 2048 (by decide +kernel)

private def w1945_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1945,4096) 12 false
  let g := ticket (1945,4096) 12 true
  .leaf ⟨40,(1924628221873464068,4052555153018976267),[g x2,f x442,g x443,g x897,g x983,f x211,g x96,g x40],[]⟩
theorem leaf1945_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1945 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1945_4096 1945 4096 (by decide +kernel)

private def w3993_4096 : Row314RegisteredPathCover.Tree Slot :=
  let g := ticket (3993,4096) 12 true
  .leaf ⟨40,(1316968599460984067,1350851717672992089),[g x2,g x24,g x25],[]⟩
theorem leaf3993_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3993 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3993_4096 3993 4096 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 25 32 :=
  halves 25 32 (halves 25 64 (halves 25 128 (leaf25_256 iv bk) (halves 153 256 (halves 153 512 (leaf153_1024 iv bk) (leaf665_1024 iv bk)) (halves 409 512 (leaf409_1024 iv bk) (halves 921 1024 (leaf921_2048 iv bk) (halves 1945 2048 (leaf1945_4096 iv bk) (leaf3993_4096 iv bk)))))) (halves 89 128 (halves 89 256 (leaf89_512 iv bk) (leaf345_512 iv bk)) (leaf217_256 iv bk))) (halves 57 64 (halves 57 128 (leaf57_256 iv bk) (leaf185_256 iv bk)) (leaf121_128 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid025
