import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid002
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

private def w128_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (128,4096) 12 false
  let g := ticket (128,4096) 12 true
  .leaf ⟨40,(42252411187051019,1350851717672992089),[g x48,f x49,f x1298,g x1299,f x1300,f x13,f x633,f x1231,f x1,g x510,g x618,g x619],[]⟩
theorem leaf128_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 128 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w128_4096 128 4096 (by decide +kernel)

private def w384_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (384,1024) 10 false
  let g := ticket (384,1024) 10 true
  .leaf ⟨38,(168907524722150698,450283905890997363),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x34,f x554,f x555,g x238,g x461,g x462],[]⟩
theorem leaf384_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 384 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w384_1024 384 1024 (by decide +kernel)

private def w640_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (640,4096) 12 false
  let g := ticket (640,4096) 12 true
  .leaf ⟨40,(633326627688525089,4052555153018976267),[f x71,g x72,f x46,f x432,f x433,g x650,f x1313,g x1314,f x709,f x1315,g x707,g x461,g x462],[]⟩
theorem leaf640_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 640 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w640_4096 640 4096 (by decide +kernel)

private def w896_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (896,4096) 12 false
  let g := ticket (896,4096) 12 true
  .leaf ⟨40,(2659833974256633314,12157665459056928801),[f x71,g x72,f x46,f x65,g x66,f x130,g x131,f x164,g x163,g x461,g x462],[]⟩
theorem leaf896_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 896 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w896_4096 896 4096 (by decide +kernel)

private def w1152_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1152,8192) 13 false
  let g := ticket (1152,8192) 13 true
  .leaf ⟨41,(21109185589183280,150094635296999121),[g x48,f x49,f x1298,g x1299,f x1300,f x13,f x598,g x1536,f x880,g x461,g x462],[]⟩
theorem leaf1152_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1152 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1152_8192 1152 8192 (by decide +kernel)

private def w1664_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1664,4096) 12 false
  let g := ticket (1664,4096) 12 true
  .leaf ⟨40,(548821805314423052,1350851717672992089),[f x71,g x72,f x46,f x432,f x433,f x359,g x360,f x361,g x238,g x461,g x462],[]⟩
theorem leaf1664_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1664 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1664_4096 1664 4096 (by decide +kernel)

private def w1920_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1920,4096) 12 false
  let g := ticket (1920,4096) 12 true
  .leaf ⟨40,(633250037668985057,1350851717672992089),[f x71,g x72,f x46,f x432,f x433,g x650,f x1313,g x1314,f x709,f x1315,g x707,f x6,f x97,f x1372,f x630,f x114,f x164,g x163,g x461,g x462],[]⟩
theorem leaf1920_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1920 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1920_4096 1920 4096 (by decide +kernel)

private def w2176_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2176,4096) 12 false
  let g := ticket (2176,4096) 12 true
  .leaf ⟨40,(239226090007849021,450283905890997363),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x34,f x554,f x555,g x238,g x461,g x462],[]⟩
theorem leaf2176_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2176 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2176_4096 2176 4096 (by decide +kernel)

private def w2688_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2688,4096) 12 false
  let g := ticket (2688,4096) 12 true
  .leaf ⟨40,(886534734732671074,1350851717672992089),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x33,g x32,f x31,g x30,f x333,g x1322,g x461,g x462],[]⟩
theorem leaf2688_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2688 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2688_4096 2688 4096 (by decide +kernel)

private def w2944_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2944,4096) 12 false
  let g := ticket (2944,4096) 12 true
  .leaf ⟨40,(2912888901261699238,4052555153018976267),[g x48,f x49,f x5,f x194,f x1329,g x1330,g x898,g x1123,f x192,g x193,f x18,f x1331,f x889,f x890],[]⟩
theorem leaf2944_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2944 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2944_4096 2944 4096 (by decide +kernel)

private def w3200_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3200,4096) 12 false
  let g := ticket (3200,4096) 12 true
  .leaf ⟨40,(351797066480598362,450283905890997363),[g x48,f x49,f x1298,g x1299,f x1300,f x13,f x633,f x1231,f x1,g x510,f x164,g x163,g x461,g x462],[]⟩
theorem leaf3200_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3200 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3200_4096 3200 4096 (by decide +kernel)

private def w3712_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3712,4096) 12 false
  let g := ticket (3712,4096) 12 true
  .leaf ⟨40,(408082554716973032,450283905890997363),[g x48,f x49,f x1298,g x1299,f x1300,f x13,f x633,g x1244,f x1322,f x1323,f x1324,g x461,g x462],[]⟩
theorem leaf3712_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3712 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3712_4096 3712 4096 (by decide +kernel)

private def w3968_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3968,4096) 12 false
  let g := ticket (3968,4096) 12 true
  .leaf ⟨40,(3926027689516443305,4052555153018976267),[f x71,g x72,f x46,f x65,g x66,f x130,g x131,f x101,g x102,g x103,g x468,f x1325,g x1326],[]⟩
theorem leaf3968_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3968 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3968_4096 3968 4096 (by decide +kernel)

private def w5248_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5248,8192) 13 false
  let g := ticket (5248,8192) 13 true
  .leaf ⟨41,(288469509713048522,450283905890997363),[g x48,f x49,f x1298,g x1299,f x1300,f x13,f x633,f x1231,f x6,f x630,f x114],[]⟩
theorem leaf5248_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5248 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5248_8192 5248 8192 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 128 256 :=
  halves 128 256 (halves 128 512 (halves 128 1024 (halves 128 2048 (leaf128_4096 iv bk) (leaf2176_4096 iv bk)) (halves 1152 2048 (halves 1152 4096 (leaf1152_8192 iv bk) (leaf5248_8192 iv bk)) (leaf3200_4096 iv bk))) (halves 640 1024 (halves 640 2048 (leaf640_4096 iv bk) (leaf2688_4096 iv bk)) (halves 1664 2048 (leaf1664_4096 iv bk) (leaf3712_4096 iv bk)))) (halves 384 512 (leaf384_1024 iv bk) (halves 896 1024 (halves 896 2048 (leaf896_4096 iv bk) (leaf2944_4096 iv bk)) (halves 1920 2048 (leaf1920_4096 iv bk) (leaf3968_4096 iv bk))))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid002
