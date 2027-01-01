import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid004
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

private def w32_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (32,256) 8 false
  let g := ticket (32,256) 8 true
  .leaf ⟨36,(56489728288481417,450283905890997363),[g x48,f x49,g x50,f x51,g x52,f x53,f x54,f x14],[]⟩
theorem leaf32_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 32 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w32_256 32 256 (by decide +kernel)

private def w160_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (160,2048) 11 false
  let g := ticket (160,2048) 11 true
  .leaf ⟨39,(105611880462742538,1350851717672992089),[f x173,g x190,f x5,f x194,f x979,f x980,g x304,g x87,f x191,f x161,g x162,f x163,f x981,f x982,f x983,f x984],[]⟩
theorem leaf160_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 160 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w160_2048 160 2048 (by decide +kernel)

private def w416_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (416,16384) 14 false
  let g := ticket (416,16384) 14 true
  .leaf ⟨42,(926330664955049603,36472996377170786403),[f x184,g x183,g x68,g x69,f x21,f x22,f x23,g x24,g x110,f x25,f x279,g x278,f x169,f x120,g x121],[]⟩
theorem leaf416_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 416 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w416_16384 416 16384 (by decide +kernel)

private def w672_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (672,1024) 10 false
  let g := ticket (672,1024) 10 true
  .leaf ⟨38,(98516624417997902,150094635296999121),[f x477,f x478,g x479,f x480,g x138,g x137,g x29,g x56,f x25],[]⟩
theorem leaf672_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 672 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w672_1024 672 1024 (by decide +kernel)

private def w928_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (928,2048) 11 false
  let g := ticket (928,2048) 11 true
  .leaf ⟨39,(612181274590114571,1350851717672992089),[f x71,g x72,f x184,g x183,g x68,g x69,f x21,f x22,f x23,g x24,g x110,f x25,f x197,f x7,g x8],[]⟩
theorem leaf928_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 928 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w928_2048 928 2048 (by decide +kernel)

private def w1184_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1184,8192) 13 false
  let g := ticket (1184,8192) 13 true
  .leaf ⟨41,(195259434824809646,1350851717672992089),[f x173,g x190,f x5,f x194,f x979,f x980,g x304,g x87,f x191,g x1057,f x1365,g x1059,g x1586,f x675,f x1587,g x1588,f x1,g x455],[]⟩
theorem leaf1184_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1184 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1184_8192 1184 8192 (by decide +kernel)

private def w1440_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1440,4096) 12 false
  let g := ticket (1440,4096) 12 true
  .leaf ⟨40,(1424841306012543890,4052555153018976267),[g x48,f x49,g x50,f x60,g x59,g x58,f x14,f x853,g x18,f x279,g x278,f x120,g x121],[]⟩
theorem leaf1440_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1440 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1440_4096 1440 4096 (by decide +kernel)

private def w1952_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1952,4096) 12 false
  let g := ticket (1952,4096) 12 true
  .leaf ⟨40,(643803566713305308,1350851717672992089),[f x71,g x72,f x161,g x162,f x785],[]⟩
theorem leaf1952_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1952 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1952_4096 1952 4096 (by decide +kernel)

private def w2464_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2464,8192) 13 false
  let g := ticket (2464,8192) 13 true
  .leaf ⟨41,(3656970141400931935,12157665459056928801),[f x161,g x162,f x850,g x901,f x279,g x278,f x120,g x121],[]⟩
theorem leaf2464_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2464 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2464_8192 2464 8192 (by decide +kernel)

private def w3232_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3232,16384) 14 false
  let g := ticket (3232,16384) 14 true
  .leaf ⟨42,(266486182121528834,1350851717672992089),[f x173,g x190,f x5,f x194,f x979,f x980,g x304,g x87,f x191,f x14,f x101,g x468,g x1053,g x121],[]⟩
theorem leaf3232_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3232 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3232_16384 3232 16384 (by decide +kernel)

private def w3488_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3488,4096) 12 false
  let g := ticket (3488,4096) 12 true
  .leaf ⟨40,(1150372960840677341,1350851717672992089),[g x48,f x49,g x50,f x60,g x59,g x58,f x235,f x398,g x314,g x1289],[]⟩
theorem leaf3488_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3488 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3488_4096 3488 4096 (by decide +kernel)

private def w4000_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4000,16384) 14 false
  let g := ticket (4000,16384) 14 true
  .leaf ⟨42,(109935785462483446,450283905890997363),[g x48,f x49,g x50,g x92,f x238,g x1573],[]⟩
theorem leaf4000_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4000 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4000_16384 4000 16384 (by decide +kernel)

private def w4512_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4512,32768) 15 false
  let g := ticket (4512,32768) 15 true
  .leaf ⟨43,(1674096626541291034,12157665459056928801),[f x184,g x183,g x68,g x69,f x21,f x22,f x23,g x24,g x110,f x25,f x6,g x929,g x83],[]⟩
theorem leaf4512_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4512 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4512_32768 4512 32768 (by decide +kernel)

private def w5280_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5280,16384) 14 false
  let g := ticket (5280,16384) 14 true
  .leaf ⟨42,(145114215610217615,450283905890997363),[f x173,g x190,f x5,f x638,f x1580,f x637,f x1581,g x874,g x587,f x21,f x22,f x23,g x24,g x1420,f x1667,g x1687,g x650,f x1313,g x1314,g x1509,f x1508,f x707,g x1688,g x1689,g x1690,f x913,g x912],[]⟩
theorem leaf5280_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5280 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5280_16384 5280 16384 (by decide +kernel)

private def w6560_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6560,8192) 13 false
  let g := ticket (6560,8192) 13 true
  .leaf ⟨41,(29207408612788189007,36472996377170786403),[f x161,g x162,f x850,g x901,f x279,g x278,f x169,f x120,g x121],[]⟩
theorem leaf6560_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6560 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6560_8192 6560 8192 (by decide +kernel)

private def w7328_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7328,8192) 13 false
  let g := ticket (7328,8192) 13 true
  .leaf ⟨41,(3625194669238661138,4052555153018976267),[f x173,g x190,f x5,f x194,f x979,f x980,g x304,g x87,f x191,g x1057,f x1365,g x1059,g x1586,f x675,f x1587,g x1588,f x1],[]⟩
theorem leaf7328_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7328 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7328_8192 7328 8192 (by decide +kernel)

private def w8096_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (8096,8192) 13 false
  let g := ticket (8096,8192) 13 true
  .leaf ⟨41,(1335040571611396721,1350851717672992089),[g x48,f x49,g x50,f x60,g x59,g x58,g x191,f x87,f x304,g x980,g x979,g x194,g x246,f x238,g x1573],[]⟩
theorem leaf8096_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 8096 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w8096_8192 8096 8192 (by decide +kernel)

private def w8608_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (8608,16384) 14 false
  let g := ticket (8608,16384) 14 true
  .leaf ⟨42,(6387609617846814268,12157665459056928801),[f x184,g x183,g x68,g x69,f x21,f x22,f x23,g x24,g x110,f x25,f x6,g x928,g x929,g x70,g x121],[]⟩
theorem leaf8608_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 8608 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w8608_16384 8608 16384 (by decide +kernel)

private def w11424_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (11424,16384) 14 false
  let g := ticket (11424,16384) 14 true
  .leaf ⟨42,(2825736122874074636,4052555153018976267),[f x173,g x190,f x5,f x194,f x979,f x980,f x304,g x87,f x191,g x1057,f x1365,g x1059,g x1586,f x675,f x1587,g x1588,f x1,g x455],[]⟩
theorem leaf11424_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 11424 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w11424_16384 11424 16384 (by decide +kernel)

private def w12192_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (12192,16384) 14 false
  let g := ticket (12192,16384) 14 true
  .leaf ⟨42,(1005233215223946383,1350851717672992089),[f x71,g x72,f x161,g x162],[]⟩
theorem leaf12192_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 12192 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w12192_16384 12192 16384 (by decide +kernel)

private def w12704_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (12704,16384) 14 false
  let g := ticket (12704,16384) 14 true
  .leaf ⟨42,(3142341994203682156,4052555153018976267),[f x184,g x183,g x68,g x69,f x21,f x22,f x23,g x24,g x110,f x25,f x18,g x853],[]⟩
theorem leaf12704_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 12704 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w12704_16384 12704 16384 (by decide +kernel)

private def w13472_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (13472,16384) 14 false
  let g := ticket (13472,16384) 14 true
  .leaf ⟨42,(1110768505667148890,1350851717672992089),[f x173,g x190,f x5,f x194,f x979,f x980,f x304,g x87,f x191,f x161,g x162,f x785,f x164,g x163],[]⟩
theorem leaf13472_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 13472 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w13472_16384 13472 16384 (by decide +kernel)

private def w20896_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (20896,32768) 15 false
  let g := ticket (20896,32768) 15 true
  .leaf ⟨43,(23258788068209266304,36472996377170786403),[f x184,g x183,g x68,g x69,f x21,f x22,f x23,g x24,g x110,f x25,g x57,f x1284,g x560,g x1652,g x101],[]⟩
theorem leaf20896_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 20896 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w20896_32768 20896 32768 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 32 128 :=
  halves 32 128 (leaf32_256 iv bk) (halves 160 256 (halves 160 512 (halves 160 1024 (leaf160_2048 iv bk) (halves 1184 2048 (halves 1184 4096 (leaf1184_8192 iv bk) (halves 5280 8192 (leaf5280_16384 iv bk) (leaf13472_16384 iv bk))) (halves 3232 4096 (halves 3232 8192 (leaf3232_16384 iv bk) (leaf11424_16384 iv bk)) (leaf7328_8192 iv bk)))) (leaf672_1024 iv bk)) (halves 416 512 (halves 416 1024 (halves 416 2048 (halves 416 4096 (halves 416 8192 (leaf416_16384 iv bk) (leaf8608_16384 iv bk)) (halves 4512 8192 (halves 4512 16384 (leaf4512_32768 iv bk) (leaf20896_32768 iv bk)) (leaf12704_16384 iv bk))) (halves 2464 4096 (leaf2464_8192 iv bk) (leaf6560_8192 iv bk))) (halves 1440 2048 (leaf1440_4096 iv bk) (leaf3488_4096 iv bk))) (halves 928 1024 (leaf928_2048 iv bk) (halves 1952 2048 (leaf1952_4096 iv bk) (halves 4000 4096 (halves 4000 8192 (leaf4000_16384 iv bk) (leaf12192_16384 iv bk)) (leaf8096_8192 iv bk))))))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid004
