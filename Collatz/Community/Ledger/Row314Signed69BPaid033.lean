import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid033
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

private def w23_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (23,256) 8 false
  let g := ticket (23,256) 8 true
  .leaf ⟨36,(122742438400047437,1350851717672992089),[g x2,g x8,g x136,f x137],[]⟩
theorem leaf23_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 23 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w23_256 23 256 (by decide +kernel)

private def w55_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (55,256) 8 false
  let g := ticket (55,256) 8 true
  .leaf ⟨36,(32399878123241272,150094635296999121),[g x144,g x209,g x210,g x140,g x24,g x25,f x58,g x211,g x212,f x213,g x214,f x215,g x107,g x108],[]⟩
theorem leaf55_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 55 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w55_256 55 256 (by decide +kernel)

private def w87_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (87,2048) 11 false
  let g := ticket (87,2048) 11 true
  .leaf ⟨39,(19185640325762311,450283905890997363),[f x3,f x4,f x154,g x522,f x155,g x270,f x90,g x89,g x77,g x76,g x75,f x562,g x763,g x563,g x564,f x729,g x730,g x24,g x25,f x58,f x939,g x736,f x215,g x107,g x108],[]⟩
theorem leaf87_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 87 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w87_2048 87 2048 (by decide +kernel)

private def w119_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (119,512) 9 false
  let g := ticket (119,512) 9 true
  .leaf ⟨37,(11653922824581842,50031545098999707),[g x109,f x394,g x401,g x110,f x111,f x385],[]⟩
theorem leaf119_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 119 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w119_512 119 512 (by decide +kernel)

private def w151_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (151,512) 9 false
  let g := ticket (151,512) 9 true
  .leaf ⟨37,(399084148618271741,1350851717672992089),[g x2,f x344,f x343,g x342,f x341,g x130,g x129,g x128,f x435,f x151,g x217,f x77,f x89,g x90,f x182,f x525,f x33,g x32],[]⟩
theorem leaf151_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 151 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w151_512 151 512 (by decide +kernel)

private def w183_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (183,512) 9 false
  let g := ticket (183,512) 9 true
  .leaf ⟨37,(161170793657611249,450283905890997363),[g x144,g x209,g x210,g x140,f x37,f x38,g x421,g x107,g x108],[]⟩
theorem leaf183_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 183 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w183_512 183 512 (by decide +kernel)

private def w215_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (215,1024) 10 false
  let g := ticket (215,1024) 10 true
  .leaf ⟨38,(94656768887899292,450283905890997363),[f x3,f x4,f x154,g x522,f x155,g x270,f x90,g x89,f x152,g x151,g x8,g x136,f x137],[]⟩
theorem leaf215_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 215 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w215_1024 215 1024 (by decide +kernel)

private def w247_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (247,512) 9 false
  let g := ticket (247,512) 9 true
  .leaf ⟨37,(217456281893985920,450283905890997363),[g x144,g x209,g x210,g x140,g x24,g x25,f x58,f x33,g x32],[]⟩
theorem leaf247_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 247 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w247_512 247 512 (by decide +kernel)

private def w343_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (343,512) 9 false
  let g := ticket (343,512) 9 true
  .leaf ⟨37,(301884514248547925,450283905890997363),[f x3,f x4,f x154,g x522,f x155,g x270,f x90,g x89,f x233,g x59,g x48,f x60,f x61,f x62,g x63,g x136,f x137],[]⟩
theorem leaf343_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 343 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w343_512 343 512 (by decide +kernel)

private def w375_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (375,512) 9 false
  let g := ticket (375,512) 9 true
  .leaf ⟨37,(110009086122245087,150094635296999121),[g x144,g x209,g x210,f x195],[]⟩
theorem leaf375_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 375 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w375_512 375 512 (by decide +kernel)

private def w407_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (407,512) 9 false
  let g := ticket (407,512) 9 true
  .leaf ⟨37,(358170002484922595,450283905890997363),[g x2,f x344,f x343,g x342,f x341,g x130,g x129,g x128,f x435,f x151,g x217,f x77,f x89,g x90,f x182,g x24,g x25,f x58],[]⟩
theorem leaf407_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 407 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w407_512 407 512 (by decide +kernel)

private def w439_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (439,512) 9 false
  let g := ticket (439,512) 9 true
  .leaf ⟨37,(1158938239809329792,1350851717672992089),[g x144,g x209,g x210,g x140,g x24,g x74,f x10,g x11],[]⟩
theorem leaf439_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 439 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w439_512 439 512 (by decide +kernel)

private def w471_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (471,1024) 10 false
  let g := ticket (471,1024) 10 true
  .leaf ⟨38,(1865049708245837696,4052555153018976267),[g x196,f x197,f x198,g x719,f x720,g x721,g x722,g x723,g x195,g x140,g x24,g x25,f x58,g x455,f x33,g x32],[]⟩
theorem leaf471_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 471 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w471_1024 471 1024 (by decide +kernel)

private def w503_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (503,1024) 10 false
  let g := ticket (503,1024) 10 true
  .leaf ⟨38,(221299117419742301,450283905890997363),[g x144,g x209,g x210,f x195],[]⟩
theorem leaf503_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 503 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w503_1024 503 1024 (by decide +kernel)

private def w599_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (599,2048) 11 false
  let g := ticket (599,2048) 11 true
  .leaf ⟨39,(131756616798511652,450283905890997363),[f x3,f x4,f x154,g x522,f x155,g x270,f x90,g x89,g x77,g x76,g x75,f x562,g x763,g x563,g x564,f x729,g x730,g x8,g x389,g x801,g x800,g x945,f x946,g x947,f x215,g x107,g x108],[]⟩
theorem leaf599_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 599 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w599_2048 599 2048 (by decide +kernel)

private def w727_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (727,1024) 10 false
  let g := ticket (727,1024) 10 true
  .leaf ⟨38,(959396165500193921,1350851717672992089),[f x3,f x4,f x154,g x522,f x155,g x270,f x90,g x89,f x152,g x151,g x24,g x25,f x58,g x455,g x735,g x736,f x33,g x32],[]⟩
theorem leaf727_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 727 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w727_1024 727 1024 (by decide +kernel)

private def w983_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (983,1024) 10 false
  let g := ticket (983,1024) 10 true
  .leaf ⟨38,(1297109094918441943,1350851717672992089),[g x109,f x394,g x401,g x110,f x111,f x385,f x724,g x619,f x389,f x8,g x24,g x25,f x58,g x455,f x33,g x32],[]⟩
theorem leaf983_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 983 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w983_1024 983 1024 (by decide +kernel)

private def w1015_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1015,1024) 10 false
  let g := ticket (1015,1024) 10 true
  .leaf ⟨38,(148813690121746994,150094635296999121),[f x777,f x778,f x779,f x780,f x781,g x782,f x783,f x91,f x425,g x426,g x77,g x784,f x785,g x518,f x521,g x520,g x519,g x515,g x498,g x48,f x60,f x61,f x62,g x63],[]⟩
theorem leaf1015_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1015 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1015_1024 1015 1024 (by decide +kernel)

private def w1111_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1111,2048) 11 false
  let g := ticket (1111,2048) 11 true
  .leaf ⟨39,(732982779813782978,1350851717672992089),[f x798,f x170,g x171],[]⟩
theorem leaf1111_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1111 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1111_2048 1111 2048 (by decide +kernel)

private def w1623_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1623,2048) 11 false
  let g := ticket (1623,2048) 11 true
  .leaf ⟨39,(118966189914670111,150094635296999121),[f x3,f x4,f x154,g x522,f x155,g x270,f x90,g x89,g x77,g x76,g x75,f x562,g x763,g x563,g x564,f x729,g x730,g x24,g x25,f x58,g x408,f x33,g x32],[]⟩
theorem leaf1623_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1623 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1623_2048 1623 2048 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 23 32 :=
  halves 23 32 (halves 23 64 (halves 23 128 (leaf23_256 iv bk) (halves 151 256 (leaf151_512 iv bk) (leaf407_512 iv bk))) (halves 87 128 (halves 87 256 (halves 87 512 (halves 87 1024 (leaf87_2048 iv bk) (leaf1111_2048 iv bk)) (halves 599 1024 (leaf599_2048 iv bk) (leaf1623_2048 iv bk))) (leaf343_512 iv bk)) (halves 215 256 (halves 215 512 (leaf215_1024 iv bk) (leaf727_1024 iv bk)) (halves 471 512 (leaf471_1024 iv bk) (leaf983_1024 iv bk))))) (halves 55 64 (halves 55 128 (leaf55_256 iv bk) (halves 183 256 (leaf183_512 iv bk) (leaf439_512 iv bk))) (halves 119 128 (halves 119 256 (leaf119_512 iv bk) (leaf375_512 iv bk)) (halves 247 256 (leaf247_512 iv bk) (halves 503 512 (leaf503_1024 iv bk) (leaf1015_1024 iv bk)))))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid033
