import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid100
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

private def w3_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3,512) 9 false
  let g := ticket (3,512) 9 true
  .leaf ⟨37,(913500762377812,150094635296999121),[f x3,f x4,f x92,g x252,f x46,f x64,g x63,g x61,g x406,f x300,g x299,f x37,g x36,g x418,f x419,f x420,g x421,f x56,f x2,f x162,g x161,f x6,f x97,g x114,g x28],[]⟩
theorem leaf3_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3_512 3 512 (by decide +kernel)

private def w67_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (67,512) 9 false
  let g := ticket (67,512) 9 true
  .leaf ⟨37,(177077971570524320,1350851717672992089),[f x288,g x289,f x290,g x291,f x30,g x31,f x32,f x33,f x292,g x293,f x294,f x295,g x296,f x6,f x97,g x114,g x28],[]⟩
theorem leaf67_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 67 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w67_512 67 512 (by decide +kernel)

private def w131_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (131,512) 9 false
  let g := ticket (131,512) 9 true
  .leaf ⟨37,(115311478759882777,450283905890997363),[f x3,f x4,f x92,g x118,f x60,g x59,g x58,f x122,g x123,g x124,g x125,f x126,g x127,g x128,g x366,g x367,f x6,f x97,g x114,g x28],[]⟩
theorem leaf131_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 131 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w131_512 131 512 (by decide +kernel)

private def w195_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (195,512) 9 false
  let g := ticket (195,512) 9 true
  .leaf ⟨37,(514790900988772342,1350851717672992089),[f x3,f x4,f x92,g x118,f x60,g x59,g x58,f x122,g x123,g x124,g x125,f x126,g x127,f x265,f x264,f x211,g x212,f x213,g x214,g x215,f x6,f x97,g x114,g x28],[]⟩
theorem leaf195_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 195 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w195_512 195 512 (by decide +kernel)

private def w259_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (259,1024) 10 false
  let g := ticket (259,1024) 10 true
  .leaf ⟨38,(113941227616316059,450283905890997363),[f x3,f x4,f x92,g x118,f x60,g x59,g x58,f x122,g x123,g x124,g x125,f x126,g x127,g x128,g x366,g x367,f x6,f x97,g x114,g x28],[]⟩
theorem leaf259_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 259 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w259_1024 259 1024 (by decide +kernel)

private def w323_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (323,1024) 10 false
  let g := ticket (323,1024) 10 true
  .leaf ⟨38,(142083971734503394,450283905890997363),[f x3,f x4,f x92,g x118,f x60,g x59,g x58,f x122,g x123,g x124,g x125,f x126,g x127,f x5,f x65,g x66,f x808,f x303,g x302,f x6,f x97,g x114,g x28],[]⟩
theorem leaf323_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 323 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w323_1024 323 1024 (by decide +kernel)

private def w387_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (387,1024) 10 false
  let g := ticket (387,1024) 10 true
  .leaf ⟨38,(510680147558072188,1350851717672992089),[f x3,f x4,f x92,g x118,f x60,g x59,g x58,f x122,g x123,g x124,g x125,f x126,g x127,f x5,f x6,f x97,g x114,g x28],[]⟩
theorem leaf387_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 387 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w387_1024 387 1024 (by decide +kernel)

private def w451_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (451,512) 9 false
  let g := ticket (451,512) 9 true
  .leaf ⟨37,(3570650279475805160,4052555153018976267),[f x9,f x10,g x11,f x211,g x212,f x213,g x214,g x215,f x6,f x97,g x114,g x28],[]⟩
theorem leaf451_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 451 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w451_512 451 512 (by decide +kernel)

private def w771_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (771,2048) 11 false
  let g := ticket (771,2048) 11 true
  .leaf ⟨39,(508624770842722111,1350851717672992089),[f x1042,g x1043,g x19,g x20,f x37,g x36,g x418,f x419,f x420,g x421,f x56,f x170,g x169,g x279,g x102,f x468,f x120,g x121],[]⟩
theorem leaf771_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 771 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w771_2048 771 2048 (by decide +kernel)

private def w835_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (835,1024) 10 false
  let g := ticket (835,1024) 10 true
  .leaf ⟨38,(1101677774040006227,1350851717672992089),[f x3,f x4,f x92,g x118,f x60,g x59,g x58,f x122,g x123,g x124,g x125,f x126,g x127,f x5,f x37,g x36,g x418,f x419,f x420,g x421,f x56,f x303,g x302,f x6,f x97,g x114,g x28],[]⟩
theorem leaf835_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 835 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w835_1024 835 1024 (by decide +kernel)

private def w899_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (899,1024) 10 false
  let g := ticket (899,1024) 10 true
  .leaf ⟨38,(3558318019183704698,4052555153018976267),[f x3,f x4,f x92,g x118,f x37,g x36,g x418,f x419,f x420,g x421,f x56,g x2,f x581,g x579,f x18,f x17,g x16,g x15,g x14,f x6,f x97,g x114,g x28],[]⟩
theorem leaf899_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 899 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w899_1024 899 1024 (by decide +kernel)

private def w1795_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1795,2048) 11 false
  let g := ticket (1795,2048) 11 true
  .leaf ⟨39,(3552151889037654467,4052555153018976267),[f x3,f x4,f x92,f x6,f x97,g x114,g x28],[]⟩
theorem leaf1795_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1795 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1795_2048 1795 2048 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3 64 :=
  halves 3 64 (halves 3 128 (halves 3 256 (leaf3_512 iv bk) (halves 259 512 (leaf259_1024 iv bk) (halves 771 1024 (leaf771_2048 iv bk) (leaf1795_2048 iv bk)))) (halves 131 256 (leaf131_512 iv bk) (halves 387 512 (leaf387_1024 iv bk) (leaf899_1024 iv bk)))) (halves 67 128 (halves 67 256 (leaf67_512 iv bk) (halves 323 512 (leaf323_1024 iv bk) (leaf835_1024 iv bk))) (halves 195 256 (leaf195_512 iv bk) (leaf451_512 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid100
