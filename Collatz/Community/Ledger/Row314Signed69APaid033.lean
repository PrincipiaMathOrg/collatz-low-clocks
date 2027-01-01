import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid033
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

private def w68_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (68,2048) 11 false
  let g := ticket (68,2048) 11 true
  .leaf ⟨39,(134787265373703286,4052555153018976267),[g x20,f x21,f x22,f x23,g x24,f x6,g x150,g x149,g x195,g x70,g x28],[]⟩
theorem leaf68_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 68 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w68_2048 68 2048 (by decide +kernel)

private def w196_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (196,512) 9 false
  let g := ticket (196,512) 9 true
  .leaf ⟨37,(172476427749950801,450283905890997363),[g x20,f x21,f x22,f x23,g x24,f x6,g x150,g x149,g x195,g x70,g x28],[]⟩
theorem leaf196_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 196 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w196_512 196 512 (by decide +kernel)

private def w324_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (324,1024) 10 false
  let g := ticket (324,1024) 10 true
  .leaf ⟨38,(3848139957006451916,12157665459056928801),[g x20,f x21,f x22,f x23,g x24,f x6,g x150,g x149,g x195,g x70,g x28],[]⟩
theorem leaf324_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 324 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w324_1024 324 1024 (by decide +kernel)

private def w452_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (452,512) 9 false
  let g := ticket (452,512) 9 true
  .leaf ⟨37,(1192855142086348448,1350851717672992089),[g x191,f x192,g x193,f x194,f x6,g x150,g x149,g x195,g x70,g x28],[]⟩
theorem leaf452_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 452 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w452_512 452 512 (by decide +kernel)

private def w580_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (580,1024) 10 false
  let g := ticket (580,1024) 10 true
  .leaf ⟨38,(765284035752298235,1350851717672992089),[f x173,f x190,f x5,g x246,f x517,f x6,g x150,g x149,g x195,g x70,g x28],[]⟩
theorem leaf580_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 580 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w580_1024 580 1024 (by decide +kernel)

private def w836_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (836,1024) 10 false
  let g := ticket (836,1024) 10 true
  .leaf ⟨38,(3308990895511638772,4052555153018976267),[f x173,f x190,f x5,g x246,f x194,f x6,g x150,g x149,g x195,g x70,g x28],[]⟩
theorem leaf836_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 836 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w836_1024 836 1024 (by decide +kernel)

private def w1092_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1092,2048) 11 false
  let g := ticket (1092,2048) 11 true
  .leaf ⟨39,(6483194525649574259,12157665459056928801),[f x173,f x190,f x5,g x246,f x194,f x6,g x150,g x149,g x195,g x70,g x28],[]⟩
theorem leaf1092_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1092 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1092_2048 1092 2048 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 68 128 :=
  halves 68 128 (halves 68 256 (halves 68 512 (halves 68 1024 (leaf68_2048 iv bk) (leaf1092_2048 iv bk)) (leaf580_1024 iv bk)) (halves 324 512 (leaf324_1024 iv bk) (leaf836_1024 iv bk))) (halves 196 256 (leaf196_512 iv bk) (leaf452_512 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid033
