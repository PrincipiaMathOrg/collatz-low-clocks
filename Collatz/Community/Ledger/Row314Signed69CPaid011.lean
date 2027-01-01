import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid011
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

private def w36_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (36,128) 7 false
  let g := ticket (36,128) 7 true
  .leaf ⟨40,(92761698521931797411,328256967394537077627),[f x5,g x6,f x8,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf36_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 36 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w36_128 36 128 (by decide +kernel)

private def w100_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (100,256) 8 false
  let g := ticket (100,256) 8 true
  .leaf ⟨41,(42815030369866722704,109418989131512359209),[f x1,g x2,g x3,g x4],[]⟩
theorem leaf100_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 100 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w100_256 100 256 (by decide +kernel)

private def w228_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (228,8192) 13 false
  let g := ticket (228,8192) 13 true
  .leaf ⟨46,(246858953743295471470,8862938119652501095929),[g x0,g x74,f x75,g x12,f x129,g x16,f x15,f x14,f x85,g x106,f x231,f x108],[]⟩
theorem leaf228_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 228 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w228_8192 228 8192 (by decide +kernel)

private def w484_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (484,16384) 14 false
  let g := ticket (484,16384) 14 true
  .leaf ⟨47,(2357215964920962588230,79766443076872509863361),[f x5,g x23,g x60,f x106,g x85,g x14,g x15,g x134,f x133,g x132,f x139],[]⟩
theorem leaf484_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 484 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w484_16384 484 16384 (by decide +kernel)

private def w740_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (740,8192) 13 false
  let g := ticket (740,8192) 13 true
  .leaf ⟨46,(266930862073858929989,2954312706550833698643),[f x46,f x180,g x181,g x19],[]⟩
theorem leaf740_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 740 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w740_8192 740 8192 (by decide +kernel)

private def w996_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (996,2048) 11 false
  .leaf ⟨44,(4311037609842869796851,8862938119652501095929),[f x5,f x24,f x108],[]⟩
theorem leaf996_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 996 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w996_2048 996 2048 (by decide +kernel)

private def w1252_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1252,2048) 11 false
  let g := ticket (1252,2048) 11 true
  .leaf ⟨44,(602100541644381381538,984770902183611232881),[g x0,g x74,f x75,g x12,g x18,f x37,f x9,f x1,g x2,g x3,g x4],[]⟩
theorem leaf1252_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1252 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1252_2048 1252 2048 (by decide +kernel)

private def w1508_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1508,16384) 14 false
  let g := ticket (1508,16384) 14 true
  .leaf ⟨47,(90649613052166598206,984770902183611232881),[f x5,g x6,f x8,g x273,g x30,f x1,g x2,f x3,g x4],[]⟩
theorem leaf1508_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1508 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1508_16384 1508 16384 (by decide +kernel)

private def w1764_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1764,4096) 12 false
  let g := ticket (1764,4096) 12 true
  .leaf ⟨45,(141382211198380698293,328256967394537077627),[f x46,f x180,g x181,f x38,f x39],[]⟩
theorem leaf1764_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1764 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1764_4096 1764 4096 (by decide +kernel)

private def w2020_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2020,4096) 12 false
  let g := ticket (2020,4096) 12 true
  .leaf ⟨45,(4371253334834560172408,8862938119652501095929),[f x28,g x145],[]⟩
theorem leaf2020_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2020 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2020_4096 2020 4096 (by decide +kernel)

private def w2276_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2276,4096) 12 false
  let g := ticket (2276,4096) 12 true
  .leaf ⟨45,(1641728989104280496968,2954312706550833698643),[g x0,g x74,f x75,g x12,g x18,f x37,f x132,g x133,g x69,f x1,g x2,g x3,g x4],[]⟩
theorem leaf2276_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2276 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2276_4096 2276 4096 (by decide +kernel)

private def w2532_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2532,4096) 12 false
  let g := ticket (2532,4096) 12 true
  .leaf ⟨45,(1826373533263707603133,2954312706550833698643),[f x5,g x6,f x8,g x130],[]⟩
theorem leaf2532_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2532 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2532_4096 2532 4096 (by decide +kernel)

private def w2788_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2788,4096) 12 false
  let g := ticket (2788,4096) 12 true
  .leaf ⟨45,(2011018077423134709299,2954312706550833698643),[g x0,g x74,f x75,g x12,f x129,g x16,f x15,f x14,f x85,g x106,f x66,g x67,f x1,g x2,g x3,g x4],[]⟩
theorem leaf2788_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2788 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2788_4096 2788 4096 (by decide +kernel)

private def w3556_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3556,4096) 12 false
  .leaf ⟨45,(2564951709901416027794,2954312706550833698643),[f x5,f x108],[]⟩
theorem leaf3556_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3556 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3556_4096 3556 4096 (by decide +kernel)

private def w3812_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3812,4096) 12 false
  let g := ticket (3812,4096) 12 true
  .leaf ⟨45,(916532084686947711320,984770902183611232881),[f x46,f x180,g x181,g x19],[]⟩
theorem leaf3812_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3812 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3812_4096 3812 4096 (by decide +kernel)

private def w4068_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4068,4096) 12 false
  let g := ticket (4068,4096) 12 true
  .leaf ⟨45,(2934240798220270240124,2954312706550833698643),[f x46,f x180,g x181,g x57],[]⟩
theorem leaf4068_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4068 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4068_4096 4068 4096 (by decide +kernel)

private def w4324_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4324,8192) 13 false
  let g := ticket (4324,8192) 13 true
  .leaf ⟨46,(14034984040708638058304,26588814358957503287787),[f x5,g x6,f x8,f x108],[]⟩
theorem leaf4324_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4324 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4324_8192 4324 8192 (by decide +kernel)

private def w4580_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4580,8192) 13 false
  let g := ticket (4580,8192) 13 true
  .leaf ⟨46,(4955294829808686678682,8862938119652501095929),[g x0,g x74,f x75,g x12,f x129,f x232,f x1,g x2,f x3,g x4],[]⟩
theorem leaf4580_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4580 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4580_8192 4580 8192 (by decide +kernel)

private def w4836_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4836,8192) 13 false
  let g := ticket (4836,8192) 13 true
  .leaf ⟨46,(581362405116425259770,984770902183611232881),[g x115,g x116,f x1,g x2,g x3,g x4],[]⟩
theorem leaf4836_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4836 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4836_8192 4836 8192 (by decide +kernel)

private def w5604_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5604,8192) 13 false
  let g := ticket (5604,8192) 13 true
  .leaf ⟨46,(2021054031588416438558,2954312706550833698643),[f x46,f x180,g x181,g x57,f x146,f x33,f x231,f x108],[]⟩
theorem leaf5604_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5604 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5604_8192 5604 8192 (by decide +kernel)

private def w8676_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (8676,16384) 14 false
  let g := ticket (8676,16384) 14 true
  .leaf ⟨47,(14080145834452405839970,26588814358957503287787),[f x5,g x23,g x60,f x139],[]⟩
theorem leaf8676_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 8676 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w8676_16384 8676 16384 (by decide +kernel)

private def w9700_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (9700,16384) 14 false
  let g := ticket (9700,16384) 14 true
  .leaf ⟨47,(1749105192431916643940,2954312706550833698643),[f x46,f x180,g x181,f x27,g x78,g x76,f x197],[]⟩
theorem leaf9700_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 9700 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w9700_16384 9700 16384 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 36 64 :=
  halves 36 64 (leaf36_128 iv bk) (halves 100 128 (leaf100_256 iv bk) (halves 228 256 (halves 228 512 (halves 228 1024 (halves 228 2048 (halves 228 4096 (leaf228_8192 iv bk) (leaf4324_8192 iv bk)) (leaf2276_4096 iv bk)) (leaf1252_2048 iv bk)) (halves 740 1024 (halves 740 2048 (halves 740 4096 (leaf740_8192 iv bk) (leaf4836_8192 iv bk)) (leaf2788_4096 iv bk)) (halves 1764 2048 (leaf1764_4096 iv bk) (leaf3812_4096 iv bk)))) (halves 484 512 (halves 484 1024 (halves 484 2048 (halves 484 4096 (halves 484 8192 (leaf484_16384 iv bk) (leaf8676_16384 iv bk)) (leaf4580_8192 iv bk)) (leaf2532_4096 iv bk)) (halves 1508 2048 (halves 1508 4096 (halves 1508 8192 (leaf1508_16384 iv bk) (leaf9700_16384 iv bk)) (leaf5604_8192 iv bk)) (leaf3556_4096 iv bk))) (halves 996 1024 (leaf996_2048 iv bk) (halves 2020 2048 (leaf2020_4096 iv bk) (leaf4068_4096 iv bk))))))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid011
