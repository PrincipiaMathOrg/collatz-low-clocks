import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid053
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

private def w60_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (60,512) 9 false
  let g := ticket (60,512) 9 true
  .leaf ⟨37,(158609295742963880,1350851717672992089),[f x3,g x190,f x123,g x122,f x58,f x59,g x60,f x44,f x45,f x46,f x375,f x376,g x377,f x378,g x379,g x20,f x21,f x22,f x23,g x24,f x89,g x91],[]⟩
theorem leaf60_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 60 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w60_512 60 512 (by decide +kernel)

private def w124_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (124,2048) 11 false
  let g := ticket (124,2048) 11 true
  .leaf ⟨39,(81866440113021973,1350851717672992089),[f x173,f x976,g x50,f x118,f x210,f x333,g x334,f x916,f x977,f x446,f x139,f x530,g x978,f x487,g x486,f x853],[]⟩
theorem leaf124_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 124 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w124_2048 124 2048 (by decide +kernel)

private def w188_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (188,512) 9 false
  let g := ticket (188,512) 9 true
  .leaf ⟨37,(496322225161211902,1350851717672992089),[f x299,g x300,f x63,g x64,g x46,g x45,g x44,f x79,g x301,g x29,g x20,f x21,f x22,f x23,g x24,f x89,g x91],[]⟩
theorem leaf188_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 188 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w188_512 188 512 (by decide +kernel)

private def w252_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (252,1024) 10 false
  let g := ticket (252,1024) 10 true
  .leaf ⟨38,(110863114978389319,450283905890997363),[g x239,f x761,g x762,g x128,f x246,g x5,g x210,g x118,f x301,g x79,g x78,g x29,g x20,f x21,f x22,f x23,g x24,g x131,g x70,g x28],[]⟩
theorem leaf252_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 252 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w252_1024 252 1024 (by decide +kernel)

private def w316_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (316,512) 9 false
  let g := ticket (316,512) 9 true
  .leaf ⟨37,(278011718193153308,450283905890997363),[f x252,f x251,f x58,f x59,g x60,f x44,f x45,f x46,f x375,f x376,g x377,f x378,g x379,g x20,f x21,f x22,f x23,g x24,f x89,g x91],[]⟩
theorem leaf316_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 316 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w316_512 316 512 (by decide +kernel)

private def w380_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (380,512) 9 false
  .leaf ⟨37,(1002891619288583936,1350851717672992089),[f x14],[]⟩
theorem leaf380_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 380 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w380_512 380 512 (by decide +kernel)

private def w444_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (444,512) 9 false
  let g := ticket (444,512) 9 true
  .leaf ⟨37,(3515244251993123840,4052555153018976267),[f x3,g x190,f x84,f x123,g x122,f x58,f x59,g x60,g x19,g x20,f x21,f x22,f x23,g x24,f x89,g x91],[]⟩
theorem leaf444_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 444 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w444_512 444 512 (by decide +kernel)

private def w508_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (508,1024) 10 false
  .leaf ⟨38,(223434091451138660,450283905890997363),[f x447,f x448],[]⟩
theorem leaf508_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 508 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w508_1024 508 1024 (by decide +kernel)

private def w636_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (636,16384) 14 false
  let g := ticket (636,16384) 14 true
  .leaf ⟨42,(157342263574226249,4052555153018976267),[g x239,f x761,g x762,f x496,g x495,g x494,f x493,g x139,g x446,f x530,g x978,f x487,g x486,f x853],[]⟩
theorem leaf636_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 636 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w636_16384 636 16384 (by decide +kernel)

private def w764_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (764,2048) 11 false
  let g := ticket (764,2048) 11 true
  .leaf ⟨39,(504007601885832001,1350851717672992089),[g x239,f x761,g x762,g x128,f x246,g x5,g x210,g x118,f x301,g x79,g x78,g x29,g x20,f x21,f x22,f x23,g x24,g x131,f x530,g x978],[]⟩
theorem leaf764_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 764 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w764_2048 764 2048 (by decide +kernel)

private def w1020_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1020,4096) 12 false
  let g := ticket (1020,4096) 12 true
  .leaf ⟨40,(336432033297478007,1350851717672992089),[f x14,f x853,f x486,g x487,f x978,g x530,f x972,f x1275],[]⟩
theorem leaf1020_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1020 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1020_4096 1020 4096 (by decide +kernel)

private def w1148_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1148,4096) 12 false
  let g := ticket (1148,4096) 12 true
  .leaf ⟨40,(3407815345272831080,12157665459056928801),[f x299,g x300,f x63,g x64,g x46,g x45,g x44,g x78,g x29,g x20,f x9,f x10,g x11,f x530,g x978,f x487,g x486,f x853],[]⟩
theorem leaf1148_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1148 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1148_4096 1148 4096 (by decide +kernel)

private def w1660_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1660,2048) 11 false
  .leaf ⟨39,(1095005228367766040,1350851717672992089),[f x14,f x47,f x853],[]⟩
theorem leaf1660_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1660 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1660_2048 1660 2048 (by decide +kernel)

private def w1788_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1788,2048) 11 false
  let g := ticket (1788,2048) 11 true
  .leaf ⟨39,(3538300382166984137,4052555153018976267),[g x239,f x761,g x762,g x128,f x246,g x5,f x30,g x31,f x32,f x33,g x34,g x238,g x70,g x28],[]⟩
theorem leaf1788_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1788 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1788_2048 1788 2048 (by decide +kernel)

private def w2044_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2044,2048) 11 false
  let g := ticket (2044,2048) 11 true
  .leaf ⟨39,(149809991714605784,150094635296999121),[g x239,f x761,g x762,g x128,f x246,g x5,f x30,g x31,f x32,f x33,g x34,f x395,g x396],[]⟩
theorem leaf2044_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2044 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2044_2048 2044 2048 (by decide +kernel)

private def w2684_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2684,8192) 13 false
  let g := ticket (2684,8192) 13 true
  .leaf ⟨41,(147535923933688507,450283905890997363),[g x239,f x761,g x762,f x496,g x495,g x494,f x493,f x530,g x978,f x487,g x486,f x853],[]⟩
theorem leaf2684_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2684 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2684_8192 2684 8192 (by decide +kernel)

private def w3068_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3068,8192) 13 false
  let g := ticket (3068,8192) 13 true
  .leaf ⟨41,(505928946066987026,1350851717672992089),[f x14,f x853,f x486,g x487,f x978,g x530,f x664,g x1017,f x1285,f x1473,f x267,g x266,f x274],[]⟩
theorem leaf3068_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3068 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3068_8192 3068 8192 (by decide +kernel)

private def w3196_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3196,4096) 12 false
  let g := ticket (3196,4096) 12 true
  .leaf ⟨40,(3162216024933765160,4052555153018976267),[f x173,f x976,g x50,f x118,f x210,f x30,g x31,f x32,f x33,g x238,f x164,g x163,f x530,g x978,f x487,g x486,f x853],[]⟩
theorem leaf3196_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3196 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3196_4096 3196 4096 (by decide +kernel)

private def w4732_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4732,8192) 13 false
  let g := ticket (4732,8192) 13 true
  .leaf ⟨41,(2340962103657940631,4052555153018976267),[g x239,f x761,g x762,f x265,f x264,f x219,g x139,g x446,f x530,g x978,f x487,g x486,f x853],[]⟩
theorem leaf4732_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4732 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4732_8192 4732 8192 (by decide +kernel)

private def w6780_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6780,8192) 13 false
  let g := ticket (6780,8192) 13 true
  .leaf ⟨41,(1118033630637561566,1350851717672992089),[f x299,g x300,f x63,g x64,g x46,g x45,g x44,g x78,g x29,g x20,f x9,f x10,g x11,f x214,f x675,f x213,g x139,g x446,f x530,g x978,f x487,g x486,f x853],[]⟩
theorem leaf6780_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6780 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6780_8192 6780 8192 (by decide +kernel)

private def w7164_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7164,8192) 13 false
  let g := ticket (7164,8192) 13 true
  .leaf ⟨41,(393784934967827690,450283905890997363),[f x14,f x853,f x486,g x487,f x978,g x530,f x18,f x1312,g x238],[]⟩
theorem leaf7164_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7164 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7164_8192 7164 8192 (by decide +kernel)

private def w8828_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (8828,16384) 14 false
  let g := ticket (8828,16384) 14 true
  .leaf ⟨42,(727873280027904794,1350851717672992089),[f x299,g x300,f x63,g x64,g x46,g x45,g x44,g x78,g x29,g x20,f x9,f x10,g x11,f x6,g x28],[]⟩
theorem leaf8828_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 8828 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w8828_16384 8828 16384 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 60 64 :=
  halves 60 64 (halves 60 128 (halves 60 256 (leaf60_512 iv bk) (leaf316_512 iv bk)) (halves 188 256 (leaf188_512 iv bk) (leaf444_512 iv bk))) (halves 124 128 (halves 124 256 (halves 124 512 (halves 124 1024 (leaf124_2048 iv bk) (halves 1148 2048 (leaf1148_4096 iv bk) (leaf3196_4096 iv bk))) (halves 636 1024 (halves 636 2048 (halves 636 4096 (halves 636 8192 (leaf636_16384 iv bk) (leaf8828_16384 iv bk)) (leaf4732_8192 iv bk)) (halves 2684 4096 (leaf2684_8192 iv bk) (leaf6780_8192 iv bk))) (leaf1660_2048 iv bk))) (leaf380_512 iv bk)) (halves 252 256 (halves 252 512 (leaf252_1024 iv bk) (halves 764 1024 (leaf764_2048 iv bk) (leaf1788_2048 iv bk))) (halves 508 512 (leaf508_1024 iv bk) (halves 1020 1024 (halves 1020 2048 (leaf1020_4096 iv bk) (halves 3068 4096 (leaf3068_8192 iv bk) (leaf7164_8192 iv bk))) (leaf2044_2048 iv bk)))))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid053
