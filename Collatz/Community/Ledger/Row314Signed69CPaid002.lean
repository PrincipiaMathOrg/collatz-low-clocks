import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid002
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

private def w160_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (160,4096) 12 false
  let g := ticket (160,4096) 12 true
  .leaf ⟨45,(115526428786515822571,2954312706550833698643),[g x0,f x1,g x2,f x3,g x4],[]⟩
theorem leaf160_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 160 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w160_4096 160 4096 (by decide +kernel)

private def w1184_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1184,16384) 14 false
  let g := ticket (1184,16384) 14 true
  .leaf ⟨47,(17295618259840541006447,239299329230617529590083),[f x5,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf1184_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1184 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1184_16384 1184 16384 (by decide +kernel)

private def w2208_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2208,16384) 14 false
  let g := ticket (2208,16384) 14 true
  .leaf ⟨47,(3583536259639348511759,26588814358957503287787),[f x98,f x91,g x144,f x1,g x2,f x3,g x4],[]⟩
theorem leaf2208_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2208 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2208_16384 2208 16384 (by decide +kernel)

private def w3232_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3232,8192) 13 false
  let g := ticket (3232,8192) 13 true
  .leaf ⟨46,(3496891438049461644830,8862938119652501095929),[g x0,f x1,g x2,f x3,g x4],[]⟩
theorem leaf3232_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3232 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3232_8192 3232 8192 (by decide +kernel)

private def w5280_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5280,8192) 13 false
  let g := ticket (5280,8192) 13 true
  .leaf ⟨46,(17137877903887760756437,26588814358957503287787),[f x5,g x6,f x49,g x2,f x3,g x4],[]⟩
theorem leaf5280_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5280 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5280_8192 5280 8192 (by decide +kernel)

private def w6304_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6304,16384) 14 false
  let g := ticket (6304,16384) 14 true
  .leaf ⟨47,(30692219548136173001117,79766443076872509863361),[f x46,g x47,g x57,f x82,g x35,f x1,g x2,f x3,g x4],[]⟩
theorem leaf6304_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6304 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6304_16384 6304 16384 (by decide +kernel)

private def w7328_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7328,32768) 15 false
  let g := ticket (7328,32768) 15 true
  .leaf ⟨48,(5946270373406784144596,26588814358957503287787),[f x5,g x178,g x179,g x186,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf7328_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7328 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7328_32768 7328 32768 (by decide +kernel)

private def w9376_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (9376,32768) 15 false
  .leaf ⟨48,(22824213812524884300248,79766443076872509863361),[f x20],[]⟩
theorem leaf9376_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 9376 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w9376_32768 9376 32768 (by decide +kernel)

private def w10400_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (10400,16384) 14 false
  let g := ticket (10400,16384) 14 true
  .leaf ⟨47,(5625981146372700051884,8862938119652501095929),[g x0,f x98,f x91,g x144,f x1,g x2,f x3,g x4],[]⟩
theorem leaf10400_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 10400 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w10400_16384 10400 16384 (by decide +kernel)

private def w14496_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (14496,32768) 15 false
  let g := ticket (14496,32768) 15 true
  .leaf ⟨48,(35287720543286213966399,79766443076872509863361),[f x46,g x47,f x18,g x285,f x1,g x2,f x3,g x4],[]⟩
theorem leaf14496_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 14496 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w14496_32768 14496 32768 (by decide +kernel)

private def w15520_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (15520,32768) 15 false
  let g := ticket (15520,32768) 15 true
  .leaf ⟨48,(113341265668315439698886,239299329230617529590083),[f x20,f x33,g x34],[]⟩
theorem leaf15520_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 15520 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w15520_32768 15520 32768 (by decide +kernel)

private def w23712_65536 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (23712,65536) 16 false
  let g := ticket (23712,65536) 16 true
  .leaf ⟨49,(86583048987984911048204,239299329230617529590083),[f x46,g x47,f x63,g x306,f x64,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf23712_65536 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 23712 65536 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w23712_65536 23712 65536 (by decide +kernel)

private def w25760_65536 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (25760,65536) 16 false
  let g := ticket (25760,65536) 16 true
  .leaf ⟨49,(94061153026441708847893,239299329230617529590083),[g x0,f x15,f x14,f x85,g x106,g x69,f x1,g x2,f x3,g x4],[]⟩
theorem leaf25760_65536 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 25760 65536 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w25760_65536 25760 65536 (by decide +kernel)

private def w30880_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (30880,32768) 15 false
  let g := ticket (30880,32768) 15 true
  .leaf ⟨48,(25056980693907489632693,26588814358957503287787),[f x5,g x24,g x286,f x3,g x4],[]⟩
theorem leaf30880_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 30880 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w30880_32768 30880 32768 (by decide +kernel)

private def w31904_65536 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (31904,65536) 16 false
  let g := ticket (31904,65536) 16 true
  .leaf ⟨49,(116495465141812102246964,239299329230617529590083),[f x20,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf31904_65536 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 31904 65536 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w31904_65536 31904 65536 (by decide +kernel)

private def w56480_65536 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (56480,65536) 16 false
  let g := ticket (56480,65536) 16 true
  .leaf ⟨49,(68744237867764558614415,79766443076872509863361),[f x98,f x91,f x1,g x2,f x3,g x4],[]⟩
theorem leaf56480_65536 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 56480 65536 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w56480_65536 56480 65536 (by decide +kernel)

private def w58528_65536 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (58528,65536) 16 false
  let g := ticket (58528,65536) 16 true
  .leaf ⟨49,(641132452925251420928804,717897987691852588770249),[g x0,f x1,g x2,f x3,g x4],[]⟩
theorem leaf58528_65536 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 58528 65536 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w58528_65536 58528 65536 (by decide +kernel)

private def w64672_65536 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (64672,65536) 16 false
  .leaf ⟨49,(78715043252373622347335,79766443076872509863361),[f x20],[]⟩
theorem leaf64672_65536 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 64672 65536 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w64672_65536 64672 65536 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 160 1024 :=
  halves 160 1024 (halves 160 2048 (leaf160_4096 iv bk) (halves 2208 4096 (halves 2208 8192 (leaf2208_16384 iv bk) (leaf10400_16384 iv bk)) (halves 6304 8192 (leaf6304_16384 iv bk) (halves 14496 16384 (leaf14496_32768 iv bk) (leaf30880_32768 iv bk))))) (halves 1184 2048 (halves 1184 4096 (halves 1184 8192 (leaf1184_16384 iv bk) (halves 9376 16384 (leaf9376_32768 iv bk) (halves 25760 32768 (leaf25760_65536 iv bk) (leaf58528_65536 iv bk)))) (leaf5280_8192 iv bk)) (halves 3232 4096 (leaf3232_8192 iv bk) (halves 7328 8192 (halves 7328 16384 (leaf7328_32768 iv bk) (halves 23712 32768 (leaf23712_65536 iv bk) (leaf56480_65536 iv bk))) (halves 15520 16384 (leaf15520_32768 iv bk) (halves 31904 32768 (leaf31904_65536 iv bk) (leaf64672_65536 iv bk))))))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid002
