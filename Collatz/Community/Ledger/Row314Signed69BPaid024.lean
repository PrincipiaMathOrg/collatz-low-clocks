import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid024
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

private def w9_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (9,512) 9 false
  let g := ticket (9,512) 9 true
  .leaf ⟨37,(24433867544902841,1350851717672992089),[g x2,g x435,f x436,f x128,f x129,f x130,f x16,g x15,f x256,g x255,g x8],[]⟩
theorem leaf9_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 9 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w9_512 9 512 (by decide +kernel)

private def w41_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (41,4096) 12 false
  let g := ticket (41,4096) 12 true
  .leaf ⟨40,(13607762487433106,1350851717672992089),[f x860,f x773,g x772,g x713,g x712,f x60,f x61,f x62,g x63,f x194,g x193,f x440,g x55,f x552],[]⟩
theorem leaf41_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 41 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w41_4096 41 4096 (by decide +kernel)

private def w73_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (73,128) 7 false
  let g := ticket (73,128) 7 true
  .leaf ⟨35,(257720443005369136,450283905890997363),[g x2,g x26,g x24,g x25,f x10,g x11],[]⟩
theorem leaf73_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 73 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w73_128 73 128 (by decide +kernel)

private def w105_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (105,1024) 10 false
  let g := ticket (105,1024) 10 true
  .leaf ⟨38,(138859282304294429,1350851717672992089),[f x500,f x501,f x502,f x286,f x287,g x216,f x89,f x331,f x332,f x444,f x393,f x174,f x706,g x703,f x552],[]⟩
theorem leaf105_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 105 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w105_1024 105 1024 (by decide +kernel)

private def w137_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (137,512) 9 false
  let g := ticket (137,512) 9 true
  .leaf ⟨37,(1086440390889452590,4052555153018976267),[g x2,g x435,f x436,f x128,f x129,f x130,f x438,g x439,f x194,g x193,f x440],[]⟩
theorem leaf137_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 137 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w137_512 137 512 (by decide +kernel)

private def w169_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (169,256) 8 false
  let g := ticket (169,256) 8 true
  .leaf ⟨36,(99238895403936193,150094635296999121),[f x134,g x135,g x8],[]⟩
theorem leaf169_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 169 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w169_256 169 256 (by decide +kernel)

private def w233_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (233,1024) 10 false
  let g := ticket (233,1024) 10 true
  .leaf ⟨38,(102571915671139480,450283905890997363),[f x500,f x501,f x502,f x286,f x287,g x216,f x89,f x331,f x332,f x444,f x393,f x174,g x24,g x25,f x10,g x11],[]⟩
theorem leaf233_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 233 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w233_1024 233 1024 (by decide +kernel)

private def w265_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (265,1024) 10 false
  let g := ticket (265,1024) 10 true
  .leaf ⟨38,(3149368768716294986,12157665459056928801),[f x540,g x677,f x280,f x279,f x77,f x765,g x766,f x767,f x768,g x769,g x770,g x771,f x63,g x62,g x61,g x60,f x712,f x713,f x772,g x773,f x194,g x193,f x440],[]⟩
theorem leaf265_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 265 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w265_1024 265 1024 (by decide +kernel)

private def w297_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (297,512) 9 false
  let g := ticket (297,512) 9 true
  .leaf ⟨37,(784287958735960892,1350851717672992089),[f x134,g x135,g x453,f x75,f x76,f x77,f x48,g x34,f x454,f x35,f x36,g x8],[]⟩
theorem leaf297_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 297 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w297_512 297 512 (by decide +kernel)

private def w361_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (361,512) 9 false
  let g := ticket (361,512) 9 true
  .leaf ⟨37,(2859433270335254708,4052555153018976267),[f x500,f x501,f x502,f x286,f x287,g x216,f x89,f x331,f x332,f x444,f x393,f x174,g x24,g x25,f x10,g x11],[]⟩
theorem leaf361_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 361 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w361_512 361 512 (by decide +kernel)

private def w393_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (393,1024) 10 false
  let g := ticket (393,1024) 10 true
  .leaf ⟨38,(14007230853295233257,36472996377170786403),[g x2,g x435,f x436,f x128,f x129,f x130,f x140,f x194,g x193,f x440],[]⟩
theorem leaf393_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 393 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w393_1024 393 1024 (by decide +kernel)

private def w489_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (489,2048) 11 false
  let g := ticket (489,2048) 11 true
  .leaf ⟨39,(968143014647499694,4052555153018976267),[f x500,f x501,f x502,f x286,f x287,g x216,f x89,f x331,f x332,f x444,f x393,f x174,g x24,g x25,f x10,g x11],[]⟩
theorem leaf489_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 489 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w489_2048 489 2048 (by decide +kernel)

private def w553_1024 : Row314RegisteredPathCover.Tree Slot :=
  let g := ticket (553,1024) 10 true
  .leaf ⟨38,(243285636262076156,450283905890997363),[g x8],[]⟩
theorem leaf553_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 553 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w553_1024 553 1024 (by decide +kernel)

private def w617_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (617,1024) 10 false
  let g := ticket (617,1024) 10 true
  .leaf ⟨38,(2442855423422371421,4052555153018976267),[f x500,f x501,f x502,f x286,f x287,g x216,f x89,f x331,f x332,f x444,f x393,f x174,g x24,g x25,f x407,f x753,g x754,g x755,f x136,f x552],[]⟩
theorem leaf617_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 617 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w617_1024 617 1024 (by decide +kernel)

private def w745_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (745,2048) 11 false
  let g := ticket (745,2048) 11 true
  .leaf ⟨39,(1474712408774871728,4052555153018976267),[f x500,f x501,f x502,f x286,f x287,g x216,f x850,g x851,f x211,f x10,g x11],[]⟩
theorem leaf745_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 745 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w745_2048 745 2048 (by decide +kernel)

private def w777_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (777,1024) 10 false
  let g := ticket (777,1024) 10 true
  .leaf ⟨38,(3076067166081586462,4052555153018976267),[f x540,g x677,f x280,f x279,g x8,f x10,g x11],[]⟩
theorem leaf777_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 777 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w777_1024 777 1024 (by decide +kernel)

private def w905_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (905,2048) 11 false
  let g := ticket (905,2048) 11 true
  .leaf ⟨39,(5373954840313437743,12157665459056928801),[g x2,g x435,f x436,f x128,f x129,f x130,g x8],[]⟩
theorem leaf905_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 905 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w905_2048 905 2048 (by decide +kernel)

private def w1001_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1001,2048) 11 false
  let g := ticket (1001,2048) 11 true
  .leaf ⟨39,(1981281802902243761,4052555153018976267),[f x500,f x501,f x502,f x286,f x287,g x216,f x89,g x852,g x853,g x854,g x399],[]⟩
theorem leaf1001_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1001 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1001_2048 1001 2048 (by decide +kernel)

private def w1065_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1065,2048) 11 false
  let g := ticket (1065,2048) 11 true
  .leaf ⟨39,(2107924151434086770,4052555153018976267),[f x860,f x773,g x772,g x713,g x712,f x60,f x61,f x62,g x63,g x195,g x140,g x8],[]⟩
theorem leaf1065_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1065 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1065_2048 1065 2048 (by decide +kernel)

private def w1513_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1513,4096) 12 false
  let g := ticket (1513,4096) 12 true
  .leaf ⟨40,(13474892660206445225,36472996377170786403),[f x500,f x501,f x502,f x286,f x287,g x216,f x89,f x331,f x194,g x193,f x54,g x53,g x55,f x552],[]⟩
theorem leaf1513_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1513 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1513_4096 1513 4096 (by decide +kernel)

private def w1769_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1769,2048) 11 false
  let g := ticket (1769,2048) 11 true
  .leaf ⟨39,(1166996661761453287,1350851717672992089),[f x500,f x501,f x502,f x286,f x287,g x216,f x89,f x331,f x332,f x444,f x393,f x174,f x335,g x892,f x53,g x54,g x55,f x552],[]⟩
theorem leaf1769_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1769 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1769_2048 1769 2048 (by decide +kernel)

private def w1929_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1929,2048) 11 false
  let g := ticket (1929,2048) 11 true
  .leaf ⟨39,(34358362709525706431,36472996377170786403),[g x2,g x435,f x436,f x128,f x129,f x130,g x8,f x10,g x11],[]⟩
theorem leaf1929_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1929 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1929_2048 1929 2048 (by decide +kernel)

private def w2025_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2025,4096) 12 false
  let g := ticket (2025,4096) 12 true
  .leaf ⟨40,(667926563235288649,1350851717672992089),[f x500,f x501,f x502,f x286,f x287,g x216,f x89,f x331,f x332,f x444,f x393,f x174,g x8,f x877,g x993,g x799,g x40],[]⟩
theorem leaf2025_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2025 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2025_4096 2025 4096 (by decide +kernel)

private def w2089_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2089,4096) 12 false
  let g := ticket (2089,4096) 12 true
  .leaf ⟨40,(2067100863971787452,4052555153018976267),[f x3,f x194,g x193,f x440,g x55,f x552],[]⟩
theorem leaf2089_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2089 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2089_4096 2089 4096 (by decide +kernel)

private def w3561_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3561,4096) 12 false
  let g := ticket (3561,4096) 12 true
  .leaf ⟨40,(10570463616263946142,12157665459056928801),[f x500,f x501,f x502,f x286,f x287,g x216,f x89,g x852,g x853,g x854,g x399,g x400,f x194,g x193,f x54,g x53,g x55,f x552],[]⟩
theorem leaf3561_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3561 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3561_4096 3561 4096 (by decide +kernel)

private def w4073_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4073,4096) 12 false
  let g := ticket (4073,4096) 12 true
  .leaf ⟨40,(4030057266215354081,4052555153018976267),[f x500,f x501,f x502,f x286,f x287,g x216,f x89,f x331,f x332,f x444,f x393,f x174,g x24,g x25,f x10,g x11],[]⟩
theorem leaf4073_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4073 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4073_4096 4073 4096 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 9 32 :=
  halves 9 32 (halves 9 64 (halves 9 128 (halves 9 256 (leaf9_512 iv bk) (halves 265 512 (leaf265_1024 iv bk) (leaf777_1024 iv bk))) (halves 137 256 (leaf137_512 iv bk) (halves 393 512 (leaf393_1024 iv bk) (halves 905 1024 (leaf905_2048 iv bk) (leaf1929_2048 iv bk))))) (leaf73_128 iv bk)) (halves 41 64 (halves 41 128 (halves 41 256 (halves 41 512 (halves 41 1024 (halves 41 2048 (leaf41_4096 iv bk) (leaf2089_4096 iv bk)) (leaf1065_2048 iv bk)) (leaf553_1024 iv bk)) (leaf297_512 iv bk)) (leaf169_256 iv bk)) (halves 105 128 (halves 105 256 (halves 105 512 (leaf105_1024 iv bk) (leaf617_1024 iv bk)) (leaf361_512 iv bk)) (halves 233 256 (halves 233 512 (leaf233_1024 iv bk) (halves 745 1024 (leaf745_2048 iv bk) (leaf1769_2048 iv bk))) (halves 489 512 (halves 489 1024 (leaf489_2048 iv bk) (halves 1513 2048 (leaf1513_4096 iv bk) (leaf3561_4096 iv bk))) (halves 1001 1024 (leaf1001_2048 iv bk) (halves 2025 2048 (leaf2025_4096 iv bk) (leaf4073_4096 iv bk)))))))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid024
