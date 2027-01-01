import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid011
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

private def w12_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (12,512) 9 false
  let g := ticket (12,512) 9 true
  .leaf ⟨37,(10783004776047677,450283905890997363),[g x0,g x1,f x2,f x3,f x4,g x5,g x6,g x7,g x24,g x74,f x10,g x11],[]⟩
theorem leaf12_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 12 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w12_512 12 512 (by decide +kernel)

private def w28_32 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (28,32) 5 false
  let g := ticket (28,32) 5 true
  .leaf ⟨33,(14728519606009685,16677181699666569),[g x0,g x1,f x2,f x3,f x4,g x5,g x6,g x7,g x8,g x9,f x10,g x11],[]⟩
theorem leaf28_32 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 28 32 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w28_32 28 32 (by decide +kernel)

private def w44_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (44,128) 7 false
  let g := ticket (44,128) 7 true
  .leaf ⟨35,(51900998525646682,150094635296999121),[g x0,g x1,f x2,f x3,f x4,g x5,g x6,g x7,g x24,g x74,f x10,g x11],[]⟩
theorem leaf44_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 44 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w44_128 44 128 (by decide +kernel)

private def w76_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (76,256) 8 false
  let g := ticket (76,256) 8 true
  .leaf ⟨36,(14904109558316077,50031545098999707),[g x0,g x1,f x2,f x3,f x4,g x5,g x6,g x7,g x24,g x74,f x10,g x11],[]⟩
theorem leaf76_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 76 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w76_256 76 256 (by decide +kernel)

private def w108_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (108,256) 8 false
  let g := ticket (108,256) 8 true
  .leaf ⟨36,(190422474261219364,450283905890997363),[g x0,g x1,f x2,f x3,f x4,g x5,g x6,g x7,g x24,g x25,f x58,f x10,g x11],[]⟩
theorem leaf108_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 108 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w108_256 108 256 (by decide +kernel)

private def w140_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (140,1024) 10 false
  let g := ticket (140,1024) 10 true
  .leaf ⟨38,(555092915619586580,4052555153018976267),[g x0,g x1,f x2,f x712,f x713,f x620,g x621,f x385,f x37,f x38,f x485,g x547,f x123,g x40],[]⟩
theorem leaf140_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 140 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w140_1024 140 1024 (by decide +kernel)

private def w204_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (204,1024) 10 false
  let g := ticket (204,1024) 10 true
  .leaf ⟨38,(29939911580861948,150094635296999121),[g x0,g x1,f x2,f x60,f x61,f x62,g x63],[]⟩
theorem leaf204_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 204 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w204_1024 204 1024 (by decide +kernel)

private def w236_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (236,256) 8 false
  let g := ticket (236,256) 8 true
  .leaf ⟨36,(1246693281620154137,1350851717672992089),[g x0,g x1,f x2,f x3,f x4,g x5,g x6,g x7,g x8,g x9,g x207,g x208],[]⟩
theorem leaf236_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 236 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w236_256 236 256 (by decide +kernel)

private def w268_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (268,2048) 11 false
  let g := ticket (268,2048) 11 true
  .leaf ⟨39,(58981239430386590,450283905890997363),[g x0,g x1,f x2,f x3,f x4,g x5,g x6,g x7,g x8,g x9,g x55],[]⟩
theorem leaf268_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 268 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w268_2048 268 2048 (by decide +kernel)

private def w396_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (396,2048) 11 false
  let g := ticket (396,2048) 11 true
  .leaf ⟨39,(784115851937165324,4052555153018976267),[g x0,g x1,f x2,f x185,f x186,g x187,f x158,f x157,f x37,f x38,g x11],[]⟩
theorem leaf396_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 396 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w396_2048 396 2048 (by decide +kernel)

private def w460_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (460,1024) 10 false
  let g := ticket (460,1024) 10 true
  .leaf ⟨38,(202390711215335185,450283905890997363),[g x0,g x1,f x2,f x3,f x4,g x5,g x6,g x7,g x24,g x25,g x455,f x10,g x11],[]⟩
theorem leaf460_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 460 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w460_1024 460 1024 (by decide +kernel)

private def w652_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (652,4096) 12 false
  let g := ticket (652,4096) 12 true
  .leaf ⟨40,(1936027869096806036,12157665459056928801),[g x0,g x1,f x2,f x3,f x4,g x5,f x31,f x140,f x37,f x123,g x40],[]⟩
theorem leaf652_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 652 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w652_4096 652 4096 (by decide +kernel)

private def w716_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (716,2048) 11 false
  let g := ticket (716,2048) 11 true
  .leaf ⟨39,(157480843844042263,450283905890997363),[g x0,g x1,f x2,g x196,f x832,g x833,f x193,g x194],[]⟩
theorem leaf716_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 716 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w716_2048 716 2048 (by decide +kernel)

private def w780_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (780,1024) 10 false
  let g := ticket (780,1024) 10 true
  .leaf ⟨38,(343104431806271861,450283905890997363),[g x0,g x1,f x2,g x196,f x678,g x679,f x680],[]⟩
theorem leaf780_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 780 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w780_1024 780 1024 (by decide +kernel)

private def w908_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (908,1024) 10 false
  let g := ticket (908,1024) 10 true
  .leaf ⟨38,(399389920042646531,450283905890997363),[g x0,g x1,f x2,f x3,f x4,g x5,g x6,g x7,g x8,g x9],[]⟩
theorem leaf908_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 908 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w908_1024 908 1024 (by decide +kernel)

private def w972_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (972,1024) 10 false
  let g := ticket (972,1024) 10 true
  .leaf ⟨38,(1282597992482501600,1350851717672992089),[g x0,g x1,f x2,f x3,f x4,g x5,g x6,g x7,f x706,f x707,g x440,f x193,g x194],[]⟩
theorem leaf972_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 972 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w972_1024 972 1024 (by decide +kernel)

private def w1292_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1292,2048) 11 false
  let g := ticket (1292,2048) 11 true
  .leaf ⟨39,(94707730791961757,150094635296999121),[g x0,g x1,f x2,f x60,f x61,f x62,g x63,f x385],[]⟩
theorem leaf1292_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1292 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1292_2048 1292 2048 (by decide +kernel)

private def w1420_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1420,4096) 12 false
  let g := ticket (1420,4096) 12 true
  .leaf ⟨40,(1405196714223326729,4052555153018976267),[g x0,g x1,f x2,f x3,f x4,g x5,f x31,f x140,f x37,f x38,g x11],[]⟩
theorem leaf1420_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1420 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1420_4096 1420 4096 (by decide +kernel)

private def w1676_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1676,2048) 11 false
  let g := ticket (1676,2048) 11 true
  .leaf ⟨39,(1105654274191341830,1350851717672992089),[g x0,g x1,f x2,f x3,f x4,g x5,g x6,g x7,g x8,g x9],[]⟩
theorem leaf1676_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1676 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1676_2048 1676 2048 (by decide +kernel)

private def w1740_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1740,2048) 11 false
  let g := ticket (1740,2048) 11 true
  .leaf ⟨39,(1147868390368622834,1350851717672992089),[g x0,g x1,f x2,f x3,f x4,g x5,g x6,g x7,g x8,g x930,f x931,f x202,f x201,f x932,f x933,f x934,f x391,f x666,f x547,g x485,g x38,g x37],[]⟩
theorem leaf1740_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1740 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1740_2048 1740 2048 (by decide +kernel)

private def w2700_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2700,4096) 12 false
  let g := ticket (2700,4096) 12 true
  .leaf ⟨40,(2671620199541756812,4052555153018976267),[g x0,g x1,f x2,f x3,f x4,g x5,g x6,g x7,g x24,g x74,g x989,f x990,f x10,g x11],[]⟩
theorem leaf2700_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2700 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2700_4096 2700 4096 (by decide +kernel)

private def w3468_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3468,4096) 12 false
  let g := ticket (3468,4096) 12 true
  .leaf ⟨40,(1143824763577604954,1350851717672992089),[g x0,g x1,f x2,f x712,f x713,f x620,g x621,f x385,f x37,f x38,g x11],[]⟩
theorem leaf3468_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3468 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3468_4096 3468 4096 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 12 16 :=
  halves 12 16 (halves 12 32 (halves 12 64 (halves 12 128 (halves 12 256 (leaf12_512 iv bk) (halves 268 512 (halves 268 1024 (leaf268_2048 iv bk) (leaf1292_2048 iv bk)) (leaf780_1024 iv bk))) (halves 140 256 (halves 140 512 (leaf140_1024 iv bk) (halves 652 1024 (halves 652 2048 (leaf652_4096 iv bk) (leaf2700_4096 iv bk)) (leaf1676_2048 iv bk))) (halves 396 512 (halves 396 1024 (leaf396_2048 iv bk) (halves 1420 2048 (leaf1420_4096 iv bk) (leaf3468_4096 iv bk))) (leaf908_1024 iv bk)))) (halves 76 128 (leaf76_256 iv bk) (halves 204 256 (halves 204 512 (leaf204_1024 iv bk) (halves 716 1024 (leaf716_2048 iv bk) (leaf1740_2048 iv bk))) (halves 460 512 (leaf460_1024 iv bk) (leaf972_1024 iv bk))))) (halves 44 64 (leaf44_128 iv bk) (halves 108 128 (leaf108_256 iv bk) (leaf236_256 iv bk)))) (leaf28_32 iv bk)

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid011
