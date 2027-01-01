import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid005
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

private def w8_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (8,512) 9 false
  let g := ticket (8,512) 9 true
  .leaf ⟨37,(65386455851468333,4052555153018976267),[f x50,f x75,f x76,f x77,f x509,g x510,f x511,g x512,f x513,g x59,g x48,g x109,g x110,f x111,f x136,f x37,f x38,f x485,g x547,g x487],[]⟩
theorem leaf8_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 8 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w8_512 8 512 (by decide +kernel)

private def w40_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (40,256) 8 false
  let g := ticket (40,256) 8 true
  .leaf ⟨36,(70815811758923189,450283905890997363),[f x50,f x75,f x76,f x77,g x24,g x25],[]⟩
theorem leaf40_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 40 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w40_256 40 256 (by decide +kernel)

private def w72_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (72,1024) 10 false
  let g := ticket (72,1024) 10 true
  .leaf ⟨38,(285977924989420184,4052555153018976267),[f x50,f x75,f x76,f x77,g x8,g x96,g x487],[]⟩
theorem leaf72_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 72 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w72_1024 72 1024 (by decide +kernel)

private def w104_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (104,512) 9 false
  let g := ticket (104,512) 9 true
  .leaf ⟨37,(825240547042526384,4052555153018976267),[f x50,f x75,f x76,f x77,g x24,g x25],[]⟩
theorem leaf104_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 104 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w104_512 104 512 (by decide +kernel)

private def w136_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (136,512) 9 false
  let g := ticket (136,512) 9 true
  .leaf ⟨37,(3235575732318637199,12157665459056928801),[f x50,f x75,f x76,f x77,f x509,g x510,f x511,g x512,f x513,g x59,g x48,g x109,g x110,f x111,f x514,f x54,g x53],[]⟩
theorem leaf136_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 136 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w136_512 136 512 (by decide +kernel)

private def w168_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (168,512) 9 false
  let g := ticket (168,512) 9 true
  .leaf ⟨37,(49326294117403645,150094635296999121),[f x50,f x75,f x76,f x77,f x78,g x352,f x416,f x415,g x81,f x82,g x83,g x84,g x349,g x314,g x315,g x24,g x25],[]⟩
theorem leaf168_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 168 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w168_512 168 512 (by decide +kernel)

private def w200_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (200,512) 9 false
  let g := ticket (200,512) 9 true
  .leaf ⟨37,(528364879411194811,1350851717672992089),[f x50,f x75,f x76,f x77,f x509,g x510,f x511,g x512,f x513,g x59,g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x7,f x6,f x5,f x661,f x662,g x396,f x140,g x321,f x440,g x557,f x558,f x37,f x38,f x485,g x486,g x487],[]⟩
theorem leaf200_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 200 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w200_512 200 512 (by decide +kernel)

private def w232_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (232,256) 8 false
  let g := ticket (232,256) 8 true
  .leaf ⟨36,(408528741177171211,450283905890997363),[f x50,g x169,g x95,g x94,g x239,g x240,g x311,g x312,f x34,g x48,f x82,g x83,g x84,f x313,g x314,g x315,g x24,g x25],[]⟩
theorem leaf232_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 232 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w232_256 232 256 (by decide +kernel)

private def w264_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (264,512) 9 false
  let g := ticket (264,512) 9 true
  .leaf ⟨37,(697221344120318822,1350851717672992089),[f x50,f x75,f x76,f x77,f x509,g x510,f x511,g x512,f x513,g x59,g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x41,g x182,g x553,g x535,g x382,g x271,g x272,f x384,f x383,f x274,g x89,g x24,g x25,f x514,f x54,g x53],[]⟩
theorem leaf264_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 264 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w264_512 264 512 (by decide +kernel)

private def w328_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (328,8192) 13 false
  let g := ticket (328,8192) 13 true
  .leaf ⟨41,(487168767466561595,12157665459056928801),[f x50,f x75,f x76,f x77,f x509,g x510,f x511,g x512,f x513,g x59,g x48,f x60,f x61,f x62,g x63,f x948,g x919,f x105,g x108],[]⟩
theorem leaf328_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 328 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w328_8192 328 8192 (by decide +kernel)

private def w360_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (360,512) 9 false
  let g := ticket (360,512) 9 true
  .leaf ⟨37,(950506041184004839,1350851717672992089),[g x2,g x271,g x272,f x140,g x321,f x193,g x194,f x334,g x484,f x37,f x38,f x485,g x486,g x487],[]⟩
theorem leaf360_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 360 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w360_512 360 512 (by decide +kernel)

private def w392_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (392,512) 9 false
  let g := ticket (392,512) 9 true
  .leaf ⟨37,(3104802820615700533,4052555153018976267),[f x50,f x75,f x76,f x77,f x509,g x510,f x511,g x512,f x513,g x59,g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x41,g x182,g x553,g x535,g x382,g x271,g x272,f x384,f x383,f x274,f x140,g x321,f x440,g x665,f x514,f x54,g x53],[]⟩
theorem leaf392_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 392 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w392_512 392 512 (by decide +kernel)

private def w424_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (424,512) 9 false
  let g := ticket (424,512) 9 true
  .leaf ⟨37,(373120835297709617,450283905890997363),[g x119,f x120,g x457,g x458,f x459,f x7,f x6,f x460,f x388,f x174,f x140,g x321],[]⟩
theorem leaf424_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 424 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w424_512 424 512 (by decide +kernel)

private def w456_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (456,512) 9 false
  let g := ticket (456,512) 9 true
  .leaf ⟨37,(3611372214743072567,4052555153018976267),[f x50,f x75,f x76,f x77,g x24,g x25,f x385,f x554,f x555,f x556,f x140,g x321,f x440,g x557,f x558,f x37,f x38,f x485,g x486,g x487],[]⟩
theorem leaf456_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 456 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w456_512 456 512 (by decide +kernel)

private def w584_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (584,2048) 11 false
  let g := ticket (584,2048) 11 true
  .leaf ⟨39,(1156127750749454159,4052555153018976267),[f x50,f x75,f x76,f x77,g x24,g x25,g x455,f x105,g x108],[]⟩
theorem leaf584_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 584 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w584_2048 584 2048 (by decide +kernel)

private def w840_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (840,1024) 10 false
  let g := ticket (840,1024) 10 true
  .leaf ⟨38,(369488254417072487,450283905890997363),[f x50,f x75,f x76,f x77,g x24,g x25,g x455,f x105,g x108],[]⟩
theorem leaf840_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 840 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w840_1024 840 1024 (by decide +kernel)

private def w1352_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1352,2048) 11 false
  let g := ticket (1352,2048) 11 true
  .leaf ⟨39,(891945311043856753,1350851717672992089),[f x50,f x75,f x76,f x77,f x509,g x510,f x511,g x512,f x513,g x59,g x48,f x60,f x61,f x62,g x63,f x948,g x919,g x549,g x550,g x201,g x202,g x949,f x950,g x951,g x952,f x200,f x37,f x38,f x485,g x486,g x487],[]⟩
theorem leaf1352_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1352 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1352_2048 1352 2048 (by decide +kernel)

private def w1608_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1608,2048) 11 false
  let g := ticket (1608,2048) 11 true
  .leaf ⟨39,(1060801775752980764,1350851717672992089),[f x50,f x75,f x76,f x77,g x8],[]⟩
theorem leaf1608_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1608 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1608_2048 1608 2048 (by decide +kernel)

private def w2376_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2376,4096) 12 false
  let g := ticket (2376,4096) 12 true
  .leaf ⟨40,(7053170264461587590,12157665459056928801),[f x50,f x75,f x76,f x77,f x509,g x510,f x511,g x512,f x513,g x59,g x48,f x60,f x61,f x62,g x63,f x948,g x919,g x949,f x950,g x951,g x952,f x200,f x37,f x38,f x485,g x486,g x487],[]⟩
theorem leaf2376_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2376 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2376_4096 2376 4096 (by decide +kernel)

private def w4424_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4424,8192) 13 false
  let g := ticket (4424,8192) 13 true
  .leaf ⟨41,(2188667165665008665,4052555153018976267),[f x50,f x75,f x76,f x77,f x1022,f x1028,f x37,f x38,f x485,g x486,g x487],[]⟩
theorem leaf4424_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4424 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4424_8192 4424 8192 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 8 32 :=
  halves 8 32 (halves 8 64 (halves 8 128 (halves 8 256 (leaf8_512 iv bk) (leaf264_512 iv bk)) (halves 136 256 (leaf136_512 iv bk) (leaf392_512 iv bk))) (halves 72 128 (halves 72 256 (halves 72 512 (leaf72_1024 iv bk) (halves 584 1024 (leaf584_2048 iv bk) (leaf1608_2048 iv bk))) (halves 328 512 (halves 328 1024 (halves 328 2048 (halves 328 4096 (leaf328_8192 iv bk) (leaf4424_8192 iv bk)) (leaf2376_4096 iv bk)) (leaf1352_2048 iv bk)) (leaf840_1024 iv bk))) (halves 200 256 (leaf200_512 iv bk) (leaf456_512 iv bk)))) (halves 40 64 (halves 40 128 (leaf40_256 iv bk) (halves 168 256 (leaf168_512 iv bk) (leaf424_512 iv bk))) (halves 104 128 (halves 104 256 (leaf104_512 iv bk) (leaf360_512 iv bk)) (leaf232_256 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid005
