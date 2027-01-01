import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid002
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

private def w32_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (32,2048) 11 false
  let g := ticket (32,2048) 11 true
  .leaf ⟨39,(21279164887436071,1350851717672992089),[f x50,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,g x408,f x10,g x11],[]⟩
theorem leaf32_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 32 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w32_2048 32 2048 (by decide +kernel)

private def w96_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (96,1024) 10 false
  let g := ticket (96,1024) 10 true
  .leaf ⟨38,(126986562129434147,1350851717672992089),[f x700,g x693,g x663,g x701,g x664,f x258,g x259,g x24,g x25,g x455,f x33,f x10,g x11],[]⟩
theorem leaf96_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 96 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w96_1024 96 1024 (by decide +kernel)

private def w160_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (160,1024) 10 false
  let g := ticket (160,1024) 10 true
  .leaf ⟨38,(634244383451988458,4052555153018976267),[f x50,f x75,f x76,f x77,f x233,f x288,f x581,f x582,g x583,g x584,g x585,f x48,f x803,f x804,f x89,g x5,g x6,g x7,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x8,f x54,g x703],[]⟩
theorem leaf160_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 160 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w160_1024 160 1024 (by decide +kernel)

private def w224_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (224,512) 9 false
  let g := ticket (224,512) 9 true
  .leaf ⟨37,(1775058161031348947,4052555153018976267),[g x510,f x638,g x569,g x59,g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x7,f x6,f x5,g x89,f x152,g x644,f x645,g x646,g x647,g x648,f x135,g x151,g x24,g x25,g x455,f x33,f x10,g x11],[]⟩
theorem leaf224_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 224 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w224_512 224 512 (by decide +kernel)

private def w288_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (288,512) 9 false
  let g := ticket (288,512) 9 true
  .leaf ⟨37,(84504724265137814,150094635296999121),[f x50,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,g x526,f x527,f x136,f x37,f x10,g x11],[]⟩
theorem leaf288_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 288 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w288_512 288 512 (by decide +kernel)

private def w352_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (352,512) 9 false
  let g := ticket (352,512) 9 true
  .leaf ⟨37,(929398983095364338,1350851717672992089),[f x50,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x613,f x614,g x615,g x616,g x617,g x618,g x619,f x620,g x621,g x201,g x202,g x622,g x9,f x623,f x624,g x487],[]⟩
theorem leaf352_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 352 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w352_512 352 512 (by decide +kernel)

private def w416_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (416,512) 9 false
  let g := ticket (416,512) 9 true
  .leaf ⟨37,(366085149268162783,450283905890997363),[f x581,f x582,g x583,g x584,g x585,f x48,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,g x526,f x527,f x136,f x37,f x105,g x108],[]⟩
theorem leaf416_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 416 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w416_512 416 512 (by decide +kernel)

private def w480_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (480,512) 9 false
  let g := ticket (480,512) 9 true
  .leaf ⟨37,(1267111912513612360,1350851717672992089),[g x510,f x638,g x569,g x59,g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x639,g x640,f x464,g x463,g x224,f x20,g x19,f x18,f x17,f x16,g x15,g x389,g x390,f x391,g x9,f x105,g x108],[]⟩
theorem leaf480_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 480 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w480_512 480 512 (by decide +kernel)

private def w544_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (544,4096) 12 false
  let g := ticket (544,4096) 12 true
  .leaf ⟨40,(179496047152842047,1350851717672992089),[f x50,g x144,g x145],[]⟩
theorem leaf544_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 544 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w544_4096 544 4096 (by decide +kernel)

private def w608_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (608,1024) 10 false
  let g := ticket (608,1024) 10 true
  .leaf ⟨38,(267470806988643397,450283905890997363),[f x50,f x75,f x76,f x77,f x216,g x786,g x787,f x788,g x789,g x613,f x614,g x615,f x616,g x617,g x618,g x619,f x620,g x621,g x201,g x202,g x622,g x9,f x623,f x624,g x487],[]⟩
theorem leaf608_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 608 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w608_1024 608 1024 (by decide +kernel)

private def w672_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (672,1024) 10 false
  let g := ticket (672,1024) 10 true
  .leaf ⟨38,(886840653320492197,1350851717672992089),[f x50,f x75,f x76,f x77,f x233,f x288,f x581,f x582,g x583,g x584,g x585,f x48,f x803,f x804,f x89,g x5,g x6,g x7,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,g x526,f x527,f x136,f x37,f x38,f x485,f x96,g x418,g x417,f x810,g x123,g x40],[]⟩
theorem leaf672_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 672 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w672_1024 672 1024 (by decide +kernel)

private def w1056_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1056,8192) 13 false
  let g := ticket (1056,8192) 13 true
  .leaf ⟨41,(4702758910136541782,36472996377170786403),[f x50,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,g x526,f x527,f x136,f x621,g x620,f x10,g x11],[]⟩
theorem leaf1056_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1056 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1056_8192 1056 8192 (by decide +kernel)

private def w1568_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1568,2048) 11 false
  let g := ticket (1568,2048) 11 true
  .leaf ⟨39,(1034417953142180138,1350851717672992089),[f x50,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,g x526,f x527,f x136,f x37,f x33,f x9,g x123,g x40],[]⟩
theorem leaf1568_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1568 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1568_2048 1568 2048 (by decide +kernel)

private def w2592_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2592,4096) 12 false
  let g := ticket (2592,4096) 12 true
  .leaf ⟨40,(284973968663112697,450283905890997363),[f x50,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,g x526,f x527,f x136,f x37,g x408,f x10,g x11],[]⟩
theorem leaf2592_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2592 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2592_4096 2592 4096 (by decide +kernel)

private def w3104_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3104,8192) 13 false
  let g := ticket (3104,8192) 13 true
  .leaf ⟨41,(4607002668143079461,12157665459056928801),[f x50,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,f x33,f x105,g x108],[]⟩
theorem leaf3104_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3104 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3104_8192 3104 8192 (by decide +kernel)

private def w5152_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5152,8192) 13 false
  let g := ticket (5152,8192) 13 true
  .leaf ⟨41,(7646419032907311661,12157665459056928801),[f x50,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,f x10,g x11],[]⟩
theorem leaf5152_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5152 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5152_8192 5152 8192 (by decide +kernel)

private def w7200_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7200,8192) 13 false
  let g := ticket (7200,8192) 13 true
  .leaf ⟨41,(3561945132557181287,4052555153018976267),[f x50,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,g x526,f x527,f x136,f x37],[]⟩
theorem leaf7200_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7200 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7200_8192 7200 8192 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 32 64 :=
  halves 32 64 (halves 32 128 (halves 32 256 (halves 32 512 (halves 32 1024 (leaf32_2048 iv bk) (halves 1056 2048 (halves 1056 4096 (leaf1056_8192 iv bk) (leaf5152_8192 iv bk)) (halves 3104 4096 (leaf3104_8192 iv bk) (leaf7200_8192 iv bk)))) (halves 544 1024 (halves 544 2048 (leaf544_4096 iv bk) (leaf2592_4096 iv bk)) (leaf1568_2048 iv bk))) (leaf288_512 iv bk)) (halves 160 256 (halves 160 512 (leaf160_1024 iv bk) (leaf672_1024 iv bk)) (leaf416_512 iv bk))) (halves 96 128 (halves 96 256 (halves 96 512 (leaf96_1024 iv bk) (leaf608_1024 iv bk)) (leaf352_512 iv bk)) (halves 224 256 (leaf224_512 iv bk) (leaf480_512 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid002
