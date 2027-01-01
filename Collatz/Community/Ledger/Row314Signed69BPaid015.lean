import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid015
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

private def w10_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (10,2048) 11 false
  let g := ticket (10,2048) 11 true
  .leaf ⟨39,(1644639175713461327,328256967394537077627),[g x415,g x416,f x352,g x78,g x77,g x95,g x94,g x36,g x35,f x34,g x48,f x60,f x61,f x62,g x63,f x38,g x573,g x574,g x575,f x105,g x108],[]⟩
theorem leaf10_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 10 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w10_2048 10 2048 (by decide +kernel)

private def w42_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (42,512) 9 false
  let g := ticket (42,512) 9 true
  .leaf ⟨37,(111500482160544908,1350851717672992089),[f x42,f x43,f x44,g x409,f x57,f x308,g x24,g x25],[]⟩
theorem leaf42_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 42 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w42_512 42 512 (by decide +kernel)

private def w74_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (74,128) 7 false
  let g := ticket (74,128) 7 true
  .leaf ⟨35,(2351144574181282963,4052555153018976267),[g x91,f x92,f x93,g x34,f x35,f x36,f x94,f x95,f x77,f x89,g x90,g x8,g x96,g x40],[]⟩
theorem leaf74_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 74 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w74_128 74 128 (by decide +kernel)

private def w106_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (106,512) 9 false
  let g := ticket (106,512) 9 true
  .leaf ⟨37,(2523212521827020273,12157665459056928801),[f x134,g x151,f x392,g x329,g x330,f x89,g x90,g x24,g x74,g x11],[]⟩
theorem leaf106_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 106 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w106_512 106 512 (by decide +kernel)

private def w138_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (138,1024) 10 false
  let g := ticket (138,1024) 10 true
  .leaf ⟨38,(4924599919527117484,36472996377170786403),[g x415,g x416,f x352,g x78,g x77,g x95,g x94,f x495,g x694,f x37,f x38,g x40],[]⟩
theorem leaf138_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 138 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w138_1024 138 1024 (by decide +kernel)

private def w170_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (170,256) 8 false
  let g := ticket (170,256) 8 true
  .leaf ⟨36,(2695280469472757582,4052555153018976267),[f x60,f x61,f x62,g x63,f x193,g x194,g x195,g x140,g x90,g x24,g x25],[]⟩
theorem leaf170_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 170 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w170_256 170 256 (by decide +kernel)

private def w234_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (234,512) 9 false
  let g := ticket (234,512) 9 true
  .leaf ⟨37,(5562628886591252473,12157665459056928801),[f x134,g x151,f x431,f x77,f x89,g x90,g x24,g x25,g x58,g x11],[]⟩
theorem leaf234_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 234 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w234_512 234 512 (by decide +kernel)

private def w266_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (266,8192) 13 false
  let g := ticket (266,8192) 13 true
  .leaf ⟨41,(32007570075022947023,984770902183611232881),[g x415,g x416,f x352,g x78,f x89,g x90,g x24,g x25,f x855,g x107,g x108],[]⟩
theorem leaf266_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 266 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w266_8192 266 8192 (by decide +kernel)

private def w298_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (298,512) 9 false
  let g := ticket (298,512) 9 true
  .leaf ⟨37,(2360779022991122858,4052555153018976267),[f x60,f x61,f x62,g x63,g x140,g x90,g x24,g x25],[]⟩
theorem leaf298_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 298 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w298_512 298 512 (by decide +kernel)

private def w362_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (362,1024) 10 false
  let g := ticket (362,1024) 10 true
  .leaf ⟨38,(4301022625677742337,12157665459056928801),[g x676,g x472,f x224,f x223,g x24,g x74,g x11],[]⟩
theorem leaf362_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 362 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w362_1024 362 1024 (by decide +kernel)

private def w394_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (394,512) 9 false
  let g := ticket (394,512) 9 true
  .leaf ⟨37,(9361899342546542723,12157665459056928801),[g x415,g x416,f x352,g x78,f x89,g x90,g x24,g x25],[]⟩
theorem leaf394_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 394 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w394_512 394 512 (by decide +kernel)

private def w490_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (490,1024) 10 false
  let g := ticket (490,1024) 10 true
  .leaf ⟨38,(52386577272538725932,109418989131512359209),[f x134,g x151,f x431,f x77,f x89,g x90,g x24,g x25,g x11],[]⟩
theorem leaf490_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 490 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w490_1024 490 1024 (by decide +kernel)

private def w522_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (522,1024) 10 false
  let g := ticket (522,1024) 10 true
  .leaf ⟨38,(18601973560966162385,36472996377170786403),[g x415,g x416,f x352,g x78,f x89,g x90,g x24,g x25],[]⟩
theorem leaf522_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 522 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w522_1024 522 1024 (by decide +kernel)

private def w650_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (650,2048) 11 false
  let g := ticket (650,2048) 11 true
  .leaf ⟨39,(104224941486506298086,328256967394537077627),[g x415,g x416,f x352,g x78,f x89,g x90,g x8,f x844,g x123,g x40],[]⟩
theorem leaf650_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 650 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w650_2048 650 2048 (by decide +kernel)

private def w778_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (778,2048) 11 false
  let g := ticket (778,2048) 11 true
  .leaf ⟨39,(374223005845994596310,984770902183611232881),[g x415,g x416,f x352,g x78,g x77,g x95,g x94,g x36,g x35,f x34,g x48,f x60,f x61,f x62,g x63,f x956,g x957,f x794,f x686,f x958,f x959,g x261,g x260,f x960,g x573,g x574,g x575,f x961,f x417,f x418,f x419,g x420,g x40],[]⟩
theorem leaf778_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 778 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w778_2048 778 2048 (by decide +kernel)

private def w874_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (874,2048) 11 false
  let g := ticket (874,2048) 11 true
  .leaf ⟨39,(5189927677603103369,12157665459056928801),[f x134,g x151,g x245,f x878,f x879,f x247,f x819,f x880,g x881,g x882,f x89,g x90,g x24,g x74,g x11],[]⟩
theorem leaf874_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 874 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w874_2048 874 2048 (by decide +kernel)

private def w1002_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1002,1024) 10 false
  let g := ticket (1002,1024) 10 true
  .leaf ⟨38,(35698690612764968512,36472996377170786403),[f x134,g x151,f x431,f x77,f x89,g x90,g x8,g x96,g x487],[]⟩
theorem leaf1002_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1002 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1002_1024 1002 1024 (by decide +kernel)

private def w1034_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1034,2048) 11 false
  let g := ticket (1034,2048) 11 true
  .leaf ⟨39,(55257707624327333380,109418989131512359209),[g x415,g x416,f x352,g x78,f x89,g x90,g x24,g x25,f x855,g x123,g x40],[]⟩
theorem leaf1034_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1034 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1034_2048 1034 2048 (by decide +kernel)

private def w1290_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1290,2048) 11 false
  let g := ticket (1290,2048) 11 true
  .leaf ⟨39,(68935081265766378281,109418989131512359209),[g x415,g x416,f x352,g x78,f x89,g x90,g x24,g x11],[]⟩
theorem leaf1290_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1290 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1290_2048 1290 2048 (by decide +kernel)

private def w1674_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1674,2048) 11 false
  let g := ticket (1674,2048) 11 true
  .leaf ⟨39,(89451141727924945633,109418989131512359209),[g x415,g x416,f x352,g x78,g x77,g x95,g x94,f x495,g x694,f x37,g x40],[]⟩
theorem leaf1674_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1674 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1674_2048 1674 2048 (by decide +kernel)

private def w1802_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1802,4096) 12 false
  let g := ticket (1802,4096) 12 true
  .leaf ⟨40,(144434742822966702125,328256967394537077627),[g x415,g x416,f x352,g x78,f x89,g x90,g x24,g x25],[]⟩
theorem leaf1802_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1802 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1802_4096 1802 4096 (by decide +kernel)

private def w1898_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1898,2048) 11 false
  let g := ticket (1898,2048) 11 true
  .leaf ⟨39,(3756253469043855923,4052555153018976267),[f x12,f x626,g x907,g x908,g x26,g x675,f x28,g x27,f x396,f x4,g x3,f x60,f x61,f x62,g x63,f x8,g x24,g x74,f x11],[]⟩
theorem leaf1898_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1898 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1898_2048 1898 2048 (by decide +kernel)

private def w2314_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2314,8192) 13 false
  let g := ticket (2314,8192) 13 true
  .leaf ⟨41,(278200295620925755243,984770902183611232881),[g x415,g x416,f x352,g x78,f x89,g x90,g x8,f x183,g x33,g x11],[]⟩
theorem leaf2314_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2314 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2314_8192 2314 8192 (by decide +kernel)

private def w3850_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3850,8192) 13 false
  let g := ticket (3850,8192) 13 true
  .leaf ⟨41,(462844839780352861408,984770902183611232881),[g x415,g x416,f x352,g x78,f x89,g x90,g x8,f x183,g x33,g x982,f x961,f x417,f x418,f x419,g x420,g x40],[]⟩
theorem leaf3850_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3850 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3850_8192 3850 8192 (by decide +kernel)

private def w4362_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4362,8192) 13 false
  let g := ticket (4362,8192) 13 true
  .leaf ⟨41,(174797673722276187821,328256967394537077627),[g x415,g x416,f x352,g x78,f x89,g x90,g x8,g x215,f x1027,g x1029,g x107,g x108],[]⟩
theorem leaf4362_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4362 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4362_8192 4362 8192 (by decide +kernel)

private def w6410_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6410,32768) 15 false
  let g := ticket (6410,32768) 15 true
  .leaf ⟨43,(5201453790310936758866,26588814358957503287787),[g x415,g x416,f x352,g x78,f x89,g x90,g x24,g x25,f x855,g x995,g x414],[]⟩
theorem leaf6410_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6410 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6410_32768 6410 32768 (by decide +kernel)

private def w7946_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7946,8192) 13 false
  let g := ticket (7946,8192) 13 true
  .leaf ⟨41,(2865690872616475433546,2954312706550833698643),[g x415,g x416,f x352,g x78,f x89,g x90,g x8,f x183,g x33,g x982,g x11],[]⟩
theorem leaf7946_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7946 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7946_8192 7946 8192 (by decide +kernel)

private def w14602_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (14602,16384) 14 false
  let g := ticket (14602,16384) 14 true
  .leaf ⟨42,(2633034973344513906847,2954312706550833698643),[g x415,g x416,f x352,g x78,f x89,g x90,g x24,g x25,f x855,g x107,g x108],[]⟩
theorem leaf14602_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 14602 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w14602_16384 14602 16384 (by decide +kernel)

private def w22794_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (22794,32768) 15 false
  let g := ticket (22794,32768) 15 true
  .leaf ⟨43,(6165286989929896134253,8862938119652501095929),[g x415,g x416,f x352,g x78,g x77,g x95,g x94,g x36,g x35,f x34,g x48,f x60,f x61,f x62,g x63,g x11],[]⟩
theorem leaf22794_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 22794 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w22794_32768 22794 32768 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 10 32 :=
  halves 10 32 (halves 10 64 (halves 10 128 (halves 10 256 (halves 10 512 (halves 10 1024 (leaf10_2048 iv bk) (leaf1034_2048 iv bk)) (leaf522_1024 iv bk)) (halves 266 512 (halves 266 1024 (halves 266 2048 (halves 266 4096 (leaf266_8192 iv bk) (leaf4362_8192 iv bk)) (halves 2314 4096 (leaf2314_8192 iv bk) (halves 6410 8192 (halves 6410 16384 (leaf6410_32768 iv bk) (leaf22794_32768 iv bk)) (leaf14602_16384 iv bk)))) (leaf1290_2048 iv bk)) (halves 778 1024 (leaf778_2048 iv bk) (halves 1802 2048 (leaf1802_4096 iv bk) (halves 3850 4096 (leaf3850_8192 iv bk) (leaf7946_8192 iv bk)))))) (halves 138 256 (halves 138 512 (leaf138_1024 iv bk) (halves 650 1024 (leaf650_2048 iv bk) (leaf1674_2048 iv bk))) (leaf394_512 iv bk))) (leaf74_128 iv bk)) (halves 42 64 (halves 42 128 (halves 42 256 (leaf42_512 iv bk) (leaf298_512 iv bk)) (leaf170_256 iv bk)) (halves 106 128 (halves 106 256 (leaf106_512 iv bk) (halves 362 512 (leaf362_1024 iv bk) (halves 874 1024 (leaf874_2048 iv bk) (leaf1898_2048 iv bk)))) (halves 234 256 (leaf234_512 iv bk) (halves 490 512 (leaf490_1024 iv bk) (leaf1002_1024 iv bk)))))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid015
