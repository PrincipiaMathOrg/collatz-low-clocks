import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid016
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

private def w240_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (240,16384) 14 false
  let g := ticket (240,16384) 14 true
  .leaf ⟨42,(178176966394886765,12157665459056928801),[f x173,f x5,f x6,g x28],[]⟩
theorem leaf240_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 240 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w240_16384 240 16384 (by decide +kernel)

private def w496_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (496,4096) 12 false
  let g := ticket (496,4096) 12 true
  .leaf ⟨40,(1472561956770605108,12157665459056928801),[g x311,g x312,f x29,f x44,f x45,f x46,f x21,f x22,f x23,g x24,g x114,g x630,f x875,g x462],[]⟩
theorem leaf496_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 496 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w496_4096 496 4096 (by decide +kernel)

private def w752_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (752,8192) 13 false
  let g := ticket (752,8192) 13 true
  .leaf ⟨41,(372069341326943860,4052555153018976267),[f x173,f x5,g x706,f x159,f x158,g x914,f x632,g x631,g x898,f x443,g x139,f x274,f x238,g x1566,g x462],[]⟩
theorem leaf752_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 752 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w752_8192 752 8192 (by decide +kernel)

private def w1008_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1008,2048) 11 false
  let g := ticket (1008,2048) 11 true
  .leaf ⟨39,(5984540278305442415,12157665459056928801),[f x173,f x5,g x57,g x888,f x889,f x890,f x279,g x278,f x120,g x121],[]⟩
theorem leaf1008_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1008 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1008_2048 1008 2048 (by decide +kernel)

private def w1264_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1264,16384) 14 false
  let g := ticket (1264,16384) 14 true
  .leaf ⟨42,(938031057585944815,12157665459056928801),[f x173,f x270,g x585,f x272,g x139,f x274,f x800,g x114,g x630,g x28],[]⟩
theorem leaf1264_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1264 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1264_16384 1264 16384 (by decide +kernel)

private def w1520_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1520,2048) 11 false
  let g := ticket (1520,2048) 11 true
  .leaf ⟨39,(1002661849229963846,1350851717672992089),[g x311,g x312,f x29,f x44,f x45,f x46,f x21,f x22,f x23,g x24,g x114,g x630,f x875,f x461,f x279,g x278,f x120,g x121],[]⟩
theorem leaf1520_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1520 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1520_2048 1520 2048 (by decide +kernel)

private def w1776_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1776,4096) 12 false
  let g := ticket (1776,4096) 12 true
  .leaf ⟨40,(585759156969543929,1350851717672992089),[f x173,f x5,f x6,f x70,f x1270,g x1271,g x28],[]⟩
theorem leaf1776_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1776 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1776_4096 1776 4096 (by decide +kernel)

private def w2032_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2032,16384) 14 false
  let g := ticket (2032,16384) 14 true
  .leaf ⟨42,(1507921625979238352,12157665459056928801),[f x173,f x5,g x57,f x17],[]⟩
theorem leaf2032_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2032 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2032_16384 2032 16384 (by decide +kernel)

private def w2288_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2288,4096) 12 false
  let g := ticket (2288,4096) 12 true
  .leaf ⟨40,(6791540595108011459,12157665459056928801),[f x173,f x5,g x57,f x889,f x890,g x114,g x28],[]⟩
theorem leaf2288_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2288 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2288_4096 2288 4096 (by decide +kernel)

private def w2544_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2544,4096) 12 false
  let g := ticket (2544,4096) 12 true
  .leaf ⟨40,(2517131562099689836,4052555153018976267),[f x173,f x5,g x706,f x159,f x158,g x914,f x632,g x631,g x898,f x443,g x139,f x266,g x267,g x1473,g x1285,g x664,f x163,g x164,g x1474,f x832,g x833,f x834,f x835,f x279,g x278,f x120,g x121],[]⟩
theorem leaf2544_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2544 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2544_4096 2544 4096 (by decide +kernel)

private def w2800_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2800,4096) 12 false
  let g := ticket (2800,4096) 12 true
  .leaf ⟨40,(923472086387791951,1350851717672992089),[f x173,f x5,g x57,f x142,f x120,g x121],[]⟩
theorem leaf2800_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2800 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2800_4096 2800 4096 (by decide +kernel)

private def w3312_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3312,8192) 13 false
  let g := ticket (3312,8192) 13 true
  .leaf ⟨41,(546164275548457981,1350851717672992089),[f x173,f x5,g x706,f x1016,f x224,g x219,g x586,f x161,g x162,g x114,g x630,g x70,g x28],[]⟩
theorem leaf3312_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3312 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3312_8192 3312 8192 (by decide +kernel)

private def w3824_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3824,8192) 13 false
  let g := ticket (3824,8192) 13 true
  .leaf ⟨41,(630592507903019987,1350851717672992089),[f x173,f x5,f x188,f x1528,g x17,f x47,f x1532,g x888,f x889,f x890],[]⟩
theorem leaf3824_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3824 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3824_8192 3824 8192 (by decide +kernel)

private def w4080_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4080,4096) 12 false
  let g := ticket (4080,4096) 12 true
  .leaf ⟨40,(4036839744481805936,4052555153018976267),[f x173,f x5,g x57],[]⟩
theorem leaf4080_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4080 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4080_4096 4080 4096 (by decide +kernel)

private def w4336_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4336,8192) 13 false
  let g := ticket (4336,8192) 13 true
  .leaf ⟨41,(6435186662318237930,12157665459056928801),[f x173,f x5,g x706,f x159,f x158,g x914,f x632,g x631,f x161,g x162,g x114,g x630,g x70,g x28],[]⟩
theorem leaf4336_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4336 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4336_8192 4336 8192 (by decide +kernel)

private def w4848_65536 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4848,65536) 16 false
  let g := ticket (4848,65536) 16 true
  .leaf ⟨44,(2698140282565985993,36472996377170786403),[f x173,f x30,g x31,f x32,f x33,f x318,f x317,g x42,f x373,g x372,g x238,f x279,g x278,f x169,f x1623,f x1325,f x468,f x120,g x121],[]⟩
theorem leaf4848_65536 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4848 65536 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4848_65536 4848 65536 (by decide +kernel)

private def w5360_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5360,16384) 14 false
  let g := ticket (5360,16384) 14 true
  .leaf ⟨42,(1325815807450059005,4052555153018976267),[f x173,f x270,g x585,f x272,g x139,f x274,f x800,f x120,g x121],[]⟩
theorem leaf5360_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5360 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5360_16384 5360 16384 (by decide +kernel)

private def w6128_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6128,8192) 13 false
  let g := ticket (6128,8192) 13 true
  .leaf ⟨41,(27284027944460823314,36472996377170786403),[g x48,f x49,g x50,f x60,g x59,g x58,f x14,g x47,f x17],[]⟩
theorem leaf6128_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6128 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6128_8192 6128 8192 (by decide +kernel)

private def w7408_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7408,16384) 14 false
  let g := ticket (7408,16384) 14 true
  .leaf ⟨42,(5497155604732293116,12157665459056928801),[g x48,f x49,g x50,f x60,g x59,g x58,f x14,f x1650,g x676],[]⟩
theorem leaf7408_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7408 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7408_16384 7408 16384 (by decide +kernel)

private def w7920_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7920,16384) 14 false
  let g := ticket (7920,16384) 14 true
  .leaf ⟨42,(653009183369758016,1350851717672992089),[f x173,f x5,g x706,f x159,f x158,f x443,f x161,g x162],[]⟩
theorem leaf7920_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7920 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7920_16384 7920 16384 (by decide +kernel)

private def w8432_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (8432,16384) 14 false
  let g := ticket (8432,16384) 14 true
  .leaf ⟨42,(2085669898641117055,4052555153018976267),[f x173,f x5,g x706,f x159,f x158,g x914,f x632,g x631,f x161,g x162,g x114,g x630,g x1673,f x715,f x120,g x121],[]⟩
theorem leaf8432_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 8432 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w8432_16384 8432 16384 (by decide +kernel)

private def w9456_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (9456,32768) 15 false
  let g := ticket (9456,32768) 15 true
  .leaf ⟨43,(31575887042014841471,109418989131512359209),[f x173,f x5,g x287,g x1616,f x120,g x121],[]⟩
theorem leaf9456_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 9456 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w9456_32768 9456 32768 (by decide +kernel)

private def w10224_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (10224,16384) 14 false
  let g := ticket (10224,16384) 14 true
  .leaf ⟨42,(22760263066523108258,36472996377170786403),[g x311,g x312,f x29,f x44,f x45,f x46,f x21,f x22,f x23,g x24,g x114,g x630,f x875,g x462],[]⟩
theorem leaf10224_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 10224 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w10224_16384 10224 16384 (by decide +kernel)

private def w13040_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (13040,16384) 14 false
  let g := ticket (13040,16384) 14 true
  .leaf ⟨42,(9676353106283112391,12157665459056928801),[f x173,f x5,f x89,g x91],[]⟩
theorem leaf13040_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 13040 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w13040_16384 13040 16384 (by decide +kernel)

private def w13552_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (13552,16384) 14 false
  let g := ticket (13552,16384) 14 true
  .leaf ⟨42,(10056280151878641416,12157665459056928801),[f x173,f x5,g x287,g x1616,f x120,g x121],[]⟩
theorem leaf13552_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 13552 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w13552_16384 13552 16384 (by decide +kernel)

private def w15600_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (15600,16384) 14 false
  let g := ticket (15600,16384) 14 true
  .leaf ⟨42,(3858662778086919172,4052555153018976267),[f x173,f x5,g x57,g x101,f x867,g x169,f x278,g x279,g x114,g x630,g x70,g x28],[]⟩
theorem leaf15600_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 15600 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w15600_16384 15600 16384 (by decide +kernel)

private def w16112_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (16112,16384) 14 false
  let g := ticket (16112,16384) 14 true
  .leaf ⟨42,(442811680735418020,450283905890997363),[g x311,g x312,f x29,f x44,f x45,f x46,f x1332,g x1667,g x1616,f x1513,f x1514,g x1515,g x1516,f x1517],[]⟩
theorem leaf16112_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 16112 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w16112_16384 16112 16384 (by decide +kernel)

private def w21232_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (21232,32768) 15 false
  let g := ticket (21232,32768) 15 true
  .leaf ⟨43,(70898336261152095563,109418989131512359209),[f x173,f x30,g x31,f x32,f x33,f x318,f x317,g x42,f x373,g x372,g x238,g x114,g x630,f x1270,g x1271,g x28],[]⟩
theorem leaf21232_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 21232 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w21232_32768 21232 32768 (by decide +kernel)

private def w25840_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (25840,32768) 15 false
  let g := ticket (25840,32768) 15 true
  .leaf ⟨43,(28761793869257007025,36472996377170786403),[f x173,f x270,g x585,f x272,f x139,f x274,f x800,f x120,g x121],[]⟩
theorem leaf25840_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 25840 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w25840_32768 25840 32768 (by decide +kernel)

private def w37616_65536 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (37616,65536) 16 false
  let g := ticket (37616,65536) 16 true
  .leaf ⟨44,(62803915413454137584,109418989131512359209),[f x173,f x30,g x31,f x32,f x33,f x318,f x317,g x42,f x373,g x372,f x120,g x121],[]⟩
theorem leaf37616_65536 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 37616 65536 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w37616_65536 37616 65536 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 240 256 :=
  halves 240 256 (halves 240 512 (halves 240 1024 (halves 240 2048 (halves 240 4096 (halves 240 8192 (leaf240_16384 iv bk) (leaf8432_16384 iv bk)) (leaf4336_8192 iv bk)) (leaf2288_4096 iv bk)) (halves 1264 2048 (halves 1264 4096 (halves 1264 8192 (leaf1264_16384 iv bk) (halves 9456 16384 (leaf9456_32768 iv bk) (leaf25840_32768 iv bk))) (halves 5360 8192 (leaf5360_16384 iv bk) (leaf13552_16384 iv bk))) (halves 3312 4096 (leaf3312_8192 iv bk) (halves 7408 8192 (leaf7408_16384 iv bk) (leaf15600_16384 iv bk))))) (halves 752 1024 (halves 752 2048 (halves 752 4096 (leaf752_8192 iv bk) (halves 4848 8192 (halves 4848 16384 (halves 4848 32768 (leaf4848_65536 iv bk) (leaf37616_65536 iv bk)) (leaf21232_32768 iv bk)) (leaf13040_16384 iv bk))) (leaf2800_4096 iv bk)) (halves 1776 2048 (leaf1776_4096 iv bk) (halves 3824 4096 (leaf3824_8192 iv bk) (halves 7920 8192 (leaf7920_16384 iv bk) (leaf16112_16384 iv bk)))))) (halves 496 512 (halves 496 1024 (halves 496 2048 (leaf496_4096 iv bk) (leaf2544_4096 iv bk)) (leaf1520_2048 iv bk)) (halves 1008 1024 (leaf1008_2048 iv bk) (halves 2032 2048 (halves 2032 4096 (halves 2032 8192 (leaf2032_16384 iv bk) (leaf10224_16384 iv bk)) (leaf6128_8192 iv bk)) (leaf4080_4096 iv bk))))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid016
