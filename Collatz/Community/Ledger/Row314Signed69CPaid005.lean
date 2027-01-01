import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid005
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

private def w96_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (96,16384) 14 false
  let g := ticket (96,16384) 14 true
  .leaf ⟨47,(52023969559994284523,8862938119652501095929),[g x0,g x37,f x27,g x191],[]⟩
theorem leaf96_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 96 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w96_16384 96 16384 (by decide +kernel)

private def w224_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (224,512) 9 false
  let g := ticket (224,512) 9 true
  .leaf ⟨42,(47907426615221510848,109418989131512359209),[f x5,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf224_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 224 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w224_512 224 512 (by decide +kernel)

private def w352_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (352,4096) 12 false
  let g := ticket (352,4096) 12 true
  .leaf ⟨45,(762029510718258456587,8862938119652501095929),[f x5,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf352_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 352 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w352_4096 352 4096 (by decide +kernel)

private def w480_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (480,4096) 12 false
  let g := ticket (480,4096) 12 true
  .leaf ⟨45,(346332108985799705279,2954312706550833698643),[f x20,g x34],[]⟩
theorem leaf480_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 480 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w480_4096 480 4096 (by decide +kernel)

private def w608_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (608,1024) 10 false
  let g := ticket (608,1024) 10 true
  .leaf ⟨43,(584872508087351011147,984770902183611232881),[f x5,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf608_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 608 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w608_1024 608 1024 (by decide +kernel)

private def w864_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (864,2048) 11 false
  let g := ticket (864,2048) 11 true
  .leaf ⟨44,(415532616816626909684,984770902183611232881),[f x5,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf864_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 864 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w864_2048 864 2048 (by decide +kernel)

private def w992_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (992,2048) 11 false
  let g := ticket (992,2048) 11 true
  .leaf ⟨44,(477080798203102611739,984770902183611232881),[f x20,g x34],[]⟩
theorem leaf992_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 992 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w992_2048 992 2048 (by decide +kernel)

private def w1120_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1120,2048) 11 false
  let g := ticket (1120,2048) 11 true
  .leaf ⟨44,(4847660816306204824145,8862938119652501095929),[f x28,g x36,f x1,g x2,f x3,g x4],[]⟩
theorem leaf1120_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1120 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1120_2048 1120 2048 (by decide +kernel)

private def w1376_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1376,8192) 13 false
  let g := ticket (1376,8192) 13 true
  .leaf ⟨46,(165431335590632429476,984770902183611232881),[f x5,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf1376_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1376 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1376_8192 1376 8192 (by decide +kernel)

private def w1504_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1504,4096) 12 false
  let g := ticket (1504,4096) 12 true
  .leaf ⟨45,(361636761874502709980,984770902183611232881),[f x28,g x149,g x29,f x146,f x33,g x34],[]⟩
theorem leaf1504_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1504 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1504_4096 1504 4096 (by decide +kernel)

private def w1888_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1888,4096) 12 false
  let g := ticket (1888,4096) 12 true
  .leaf ⟨45,(151319677984738754354,328256967394537077627),[g x0,g x37,f x38,f x39],[]⟩
theorem leaf1888_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1888 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1888_4096 1888 4096 (by decide +kernel)

private def w2016_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2016,2048) 11 false
  let g := ticket (2016,2048) 11 true
  .leaf ⟨44,(2908398747884724684539,2954312706550833698643),[f x20,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf2016_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2016 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2016_2048 2016 2048 (by decide +kernel)

private def w2144_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2144,8192) 13 false
  let g := ticket (2144,8192) 13 true
  .leaf ⟨46,(6959347407099341529083,26588814358957503287787),[g x0,g x37,f x38,f x39,f x1,g x2,f x3,g x4],[]⟩
theorem leaf2144_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2144 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2144_8192 2144 8192 (by decide +kernel)

private def w2400_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2400,16384) 14 false
  let g := ticket (2400,16384) 14 true
  .leaf ⟨47,(1298374642636127251138,8862938119652501095929),[g x0,f x15,f x14,g x13,g x9,f x31,f x17,g x12,g x18,f x27,g x191],[]⟩
theorem leaf2400_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2400 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2400_16384 2400 16384 (by decide +kernel)

private def w2528_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2528,4096) 12 false
  let g := ticket (2528,4096) 12 true
  .leaf ⟨45,(607829487420405518200,984770902183611232881),[g x0,f x16,g x12,g x18,f x147,g x148],[]⟩
theorem leaf2528_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2528 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2528_4096 2528 4096 (by decide +kernel)

private def w3424_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3424,4096) 12 false
  let g := ticket (3424,4096) 12 true
  .leaf ⟨45,(2469744366819211426178,2954312706550833698643),[f x28,f x82,g x35,f x1,g x2,f x3,g x4],[]⟩
theorem leaf3424_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3424 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3424_4096 3424 4096 (by decide +kernel)

private def w3552_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3552,8192) 13 false
  let g := ticket (3552,8192) 13 true
  .leaf ⟨46,(142337035494384721070,328256967394537077627),[f x5,f x6,g x35,f x1,g x2,f x3,g x4],[]⟩
theorem leaf3552_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3552 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3552_8192 3552 8192 (by decide +kernel)

private def w3936_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3936,8192) 13 false
  let g := ticket (3936,8192) 13 true
  .leaf ⟨46,(1419516727569032819255,2954312706550833698643),[g x0,f x15,f x14,g x13,g x9,f x31],[]⟩
theorem leaf3936_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3936 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3936_8192 3936 8192 (by decide +kernel)

private def w4192_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4192,8192) 13 false
  let g := ticket (4192,8192) 13 true
  .leaf ⟨46,(4535516998946239117010,8862938119652501095929),[g x0,g x37,f x27,g x78,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf4192_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4192 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4192_8192 4192 8192 (by decide +kernel)

private def w5472_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5472,16384) 14 false
  let g := ticket (5472,16384) 14 true
  .leaf ⟨47,(986725180023657068875,2954312706550833698643),[f x28,f x29,f x198,f x82,g x35,f x1,g x2,f x3,g x4],[]⟩
theorem leaf5472_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5472 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5472_16384 5472 16384 (by decide +kernel)

private def w6240_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6240,8192) 13 false
  let g := ticket (6240,8192) 13 true
  .leaf ⟨46,(6751251528859364390992,8862938119652501095929),[f x1,g x2,f x3,g x4],[]⟩
theorem leaf6240_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6240 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6240_8192 6240 8192 (by decide +kernel)

private def w6496_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6496,8192) 13 false
  let g := ticket (6496,8192) 13 true
  .leaf ⟨46,(2342739448366168350080,2954312706550833698643),[g x0,f x16,f x58,g x59,f x1,g x2,f x3,g x4],[]⟩
theorem leaf6496_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6496 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6496_8192 6496 8192 (by decide +kernel)

private def w7648_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7648,8192) 13 false
  let g := ticket (7648,8192) 13 true
  .leaf ⟨46,(919396557574959779651,984770902183611232881),[g x0,f x16],[]⟩
theorem leaf7648_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7648 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7648_8192 7648 8192 (by decide +kernel)

private def w8032_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (8032,8192) 13 false
  let g := ticket (8032,8192) 13 true
  .leaf ⟨46,(965557693614816556192,984770902183611232881),[g x0,f x15,f x14,g x13,f x48,f x1,g x2,f x3,g x4],[]⟩
theorem leaf8032_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 8032 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w8032_8192 8032 8192 (by decide +kernel)

private def w8288_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (8288,16384) 14 false
  let g := ticket (8288,16384) 14 true
  .leaf ⟨47,(1494497676462081610829,2954312706550833698643),[g x0,f x16,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf8288_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 8288 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w8288_16384 8288 16384 (by decide +kernel)

private def w10592_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (10592,16384) 14 false
  let g := ticket (10592,16384) 14 true
  .leaf ⟨47,(17189531107387133397308,26588814358957503287787),[g x0,f x15,f x14,f x17,g x12,g x18,f x27,g x191],[]⟩
theorem leaf10592_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 10592 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w10592_16384 10592 16384 (by decide +kernel)

private def w13664_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (13664,16384) 14 false
  let g := ticket (13664,16384) 14 true
  .leaf ⟨47,(7391644599897221754590,8862938119652501095929),[g x0,f x15,f x14,f x85,g x106],[]⟩
theorem leaf13664_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 13664 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w13664_16384 13664 16384 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 96 128 :=
  halves 96 128 (halves 96 256 (halves 96 512 (halves 96 1024 (halves 96 2048 (halves 96 4096 (halves 96 8192 (leaf96_16384 iv bk) (leaf8288_16384 iv bk)) (leaf4192_8192 iv bk)) (halves 2144 4096 (leaf2144_8192 iv bk) (leaf6240_8192 iv bk))) (leaf1120_2048 iv bk)) (leaf608_1024 iv bk)) (halves 352 512 (halves 352 1024 (halves 352 2048 (leaf352_4096 iv bk) (halves 2400 4096 (halves 2400 8192 (leaf2400_16384 iv bk) (leaf10592_16384 iv bk)) (leaf6496_8192 iv bk))) (halves 1376 2048 (halves 1376 4096 (leaf1376_8192 iv bk) (halves 5472 8192 (leaf5472_16384 iv bk) (leaf13664_16384 iv bk))) (leaf3424_4096 iv bk))) (halves 864 1024 (leaf864_2048 iv bk) (halves 1888 2048 (leaf1888_4096 iv bk) (halves 3936 4096 (leaf3936_8192 iv bk) (leaf8032_8192 iv bk)))))) (halves 224 256 (leaf224_512 iv bk) (halves 480 512 (halves 480 1024 (halves 480 2048 (leaf480_4096 iv bk) (leaf2528_4096 iv bk)) (halves 1504 2048 (leaf1504_4096 iv bk) (halves 3552 4096 (leaf3552_8192 iv bk) (leaf7648_8192 iv bk)))) (halves 992 1024 (leaf992_2048 iv bk) (leaf2016_2048 iv bk))))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid005
