import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid026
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

private def w5_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5,2048) 11 false
  let g := ticket (5,2048) 11 true
  .leaf ⟨39,(1156694875048550,450283905890997363),[f x3,g x5,g x6,g x7,f x181,g x157,g x158,g x883,f x272,f x271,f x331,f x884,f x393,f x885,f x388,f x174,g x8],[]⟩
theorem leaf5_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5_2048 5 2048 (by decide +kernel)

private def w21_64 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (21,64) 6 false
  let g := ticket (21,64) 6 true
  .leaf ⟨34,(5540193054603812,16677181699666569),[f x3,g x5,g x6,g x7,g x8],[]⟩
theorem leaf21_64 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 21 64 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w21_64 21 64 (by decide +kernel)

private def w37_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (37,512) 9 false
  let g := ticket (37,512) 9 true
  .leaf ⟨37,(10923174539460512,150094635296999121),[g x230,f x586,f x587,g x588,g x589,g x590,g x488,f x489,g x232,f x591,f x592,f x593,g x594,g x595,f x596,f x81,f x48,f x167,f x168,f x50,g x169,g x95,g x94,g x8],[]⟩
theorem leaf37_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 37 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w37_512 37 512 (by decide +kernel)

private def w53_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (53,512) 9 false
  let g := ticket (53,512) 9 true
  .leaf ⟨37,(578282662684879,5559060566555523),[g x109,g x499,f x141,g x395,f x63,g x62,g x61,g x60,f x152,f x223,f x464,g x463,g x224,g x559,f x560,g x561,f x50,g x169,g x95,g x94,g x8],[]⟩
theorem leaf53_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 53 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w53_512 53 512 (by decide +kernel)

private def w69_128 : Row314RegisteredPathCover.Tree Slot :=
  let g := ticket (69,128) 7 true
  .leaf ⟨35,(27072118994030608,50031545098999707),[g x8],[]⟩
theorem leaf69_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 69 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w69_128 69 128 (by decide +kernel)

private def w101_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (101,256) 8 false
  let g := ticket (101,256) 8 true
  .leaf ⟨36,(59370007903170803,150094635296999121),[f x48,f x167,f x168,f x50,g x169,g x95,g x94,g x8],[]⟩
theorem leaf101_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 101 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w101_256 101 256 (by decide +kernel)

private def w117_512 : Row314RegisteredPathCover.Tree Slot :=
  let g := ticket (117,512) 9 true
  .leaf ⟨37,(11458487101538875,50031545098999707),[g x8],[]⟩
theorem leaf117_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 117 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w117_512 117 512 (by decide +kernel)

private def w133_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (133,2048) 11 false
  let g := ticket (133,2048) 11 true
  .leaf ⟨39,(263694950939122964,4052555153018976267),[f x3,g x269,g x89,f x60,f x61,f x62,g x63,f x686,g x65],[]⟩
theorem leaf133_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 133 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w133_2048 133 2048 (by decide +kernel)

private def w165_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (165,512) 9 false
  let g := ticket (165,512) 9 true
  .leaf ⟨37,(5382981484856699,16677181699666569),[f x48,f x167,f x168,f x50,g x169,g x95,g x94,g x8],[]⟩
theorem leaf165_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 165 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w165_512 165 512 (by decide +kernel)

private def w181_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (181,256) 8 false
  let g := ticket (181,256) 8 true
  .leaf ⟨36,(11808286825942559,16677181699666569),[g x2,g x159,g x100,f x99,f x98,g x97,g x8],[]⟩
theorem leaf181_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 181 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w181_256 181 256 (by decide +kernel)

private def w229_256 : Row314RegisteredPathCover.Tree Slot :=
  let g := ticket (229,256) 8 true
  .leaf ⟨36,(44805775183890121,50031545098999707),[g x8],[]⟩
theorem leaf229_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 229 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w229_256 229 256 (by decide +kernel)

private def w245_256 : Row314RegisteredPathCover.Tree Slot :=
  let g := ticket (245,256) 8 true
  .leaf ⟨36,(15977582250859201,16677181699666569),[g x2,g x26,g x147,g x41,g x8],[]⟩
theorem leaf245_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 245 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w245_256 245 256 (by decide +kernel)

private def w261_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (261,1024) 10 false
  let g := ticket (261,1024) 10 true
  .leaf ⟨38,(114884366222846440,450283905890997363),[g x196,f x673,g x674,g x195,g x140,g x8],[]⟩
theorem leaf261_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 261 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w261_1024 261 1024 (by decide +kernel)

private def w293_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (293,512) 9 false
  let g := ticket (293,512) 9 true
  .leaf ⟨37,(28656830729320024,50031545098999707),[f x3,g x269,g x541,g x542,f x543,f x273,f x272,f x271,f x182,f x544,f x512,g x59,f x167,f x168,f x50,g x169,g x95,g x94,g x8],[]⟩
theorem leaf293_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 293 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w293_512 293 512 (by decide +kernel)

private def w309_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (309,512) 9 false
  let g := ticket (309,512) 9 true
  .leaf ⟨37,(10073438837887922,16677181699666569),[g x109,g x499,f x141,g x395,f x63,g x62,g x61,g x60,f x152,f x223,f x464,g x463,g x224,f x135,g x151],[]⟩
theorem leaf309_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 309 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w309_512 309 512 (by decide +kernel)

private def w373_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (373,512) 9 false
  let g := ticket (373,512) 9 true
  .leaf ⟨37,(109422778953116186,150094635296999121),[f x48,f x94,f x95,f x169,f x75,f x76,f x353,f x434,g x152,f x89],[]⟩
theorem leaf373_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 373 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w373_512 373 512 (by decide +kernel)

private def w389_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (389,1024) 10 false
  let g := ticket (389,1024) 10 true
  .leaf ⟨38,(513509563377663331,1350851717672992089),[f x3,g x269,g x89,f x60,f x61,f x62,g x63,f x686,g x65],[]⟩
theorem leaf389_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 389 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w389_1024 389 1024 (by decide +kernel)

private def w421_512 : Row314RegisteredPathCover.Tree Slot :=
  let g := ticket (421,512) 9 true
  .leaf ⟨37,(41164717004069951,50031545098999707),[g x8],[]⟩
theorem leaf421_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 421 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w421_512 421 512 (by decide +kernel)

private def w517_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (517,1024) 10 false
  let g := ticket (517,1024) 10 true
  .leaf ⟨38,(227455342695595781,450283905890997363),[f x3,g x269,g x89,f x60,f x61,f x62,g x63,f x395,g x141,f x385,g x111,g x731,g x732,f x733,g x734,g x117,g x118,f x331],[]⟩
theorem leaf517_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 517 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w517_1024 517 1024 (by decide +kernel)

private def w645_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (645,4096) 12 false
  let g := ticket (645,4096) 12 true
  .leaf ⟨40,(638416869596933516,4052555153018976267),[f x3,g x269,g x89,f x60,f x61,f x62,g x63,f x686,g x65],[]⟩
theorem leaf645_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 645 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w645_4096 645 4096 (by decide +kernel)

private def w773_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (773,2048) 11 false
  let g := ticket (773,2048) 11 true
  .leaf ⟨39,(1530118436257553048,4052555153018976267),[f x3,g x5,g x6,g x7,f x181,g x157,g x158,f x903,g x904,f x905,f x906,f x331,f x884,f x393,f x885,g x321,f x55,g x923,g x408,f x25,f x24,g x8],[]⟩
theorem leaf773_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 773 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w773_2048 773 2048 (by decide +kernel)

private def w901_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (901,1024) 10 false
  let g := ticket (901,1024) 10 true
  .leaf ⟨38,(3566806266642478127,4052555153018976267),[f x3,g x269,g x89,f x60,f x61,f x62,g x63,f x395,g x141,f x686,g x65],[]⟩
theorem leaf901_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 901 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w901_1024 901 1024 (by decide +kernel)

private def w1029_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1029,2048) 11 false
  let g := ticket (1029,2048) 11 true
  .leaf ⟨39,(75432882606849077,150094635296999121),[f x3,g x5,g x6,g x7,f x181,g x157,g x158,g x883,f x272,f x271,f x331,g x685,f x37,f x184,g x123,g x40],[]⟩
theorem leaf1029_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1029 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1029_2048 1029 2048 (by decide +kernel)

private def w1157_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1157,2048) 11 false
  let g := ticket (1157,2048) 11 true
  .leaf ⟨39,(763324175816203699,1350851717672992089),[f x3,g x269,g x89,f x60,f x61,f x62,g x63,f x395,g x141,g x901,f x902,f x556,f x400,f x55,g x137,g x408,f x25,f x24,g x8],[]⟩
theorem leaf1157_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1157 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1157_2048 1157 2048 (by decide +kernel)

private def w1669_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1669,2048) 11 false
  let g := ticket (1669,2048) 11 true
  .leaf ⟨39,(367012368411483907,450283905890997363),[g x196,f x840,g x841,f x334,f x321,f x37,f x184,g x123,g x40],[]⟩
theorem leaf1669_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1669 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1669_2048 1669 2048 (by decide +kernel)

private def w1797_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1797,2048) 11 false
  let g := ticket (1797,2048) 11 true
  .leaf ⟨39,(1185465337589013727,1350851717672992089),[f x3,g x5,g x6,g x7,f x181,g x157,g x158,f x903,g x904,f x905,f x906,f x331,f x884,f x393,f x885,g x321,f x703,g x706,g x8],[]⟩
theorem leaf1797_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1797 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1797_2048 1797 2048 (by decide +kernel)

private def w2693_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2693,4096) 12 false
  let g := ticket (2693,4096) 12 true
  .leaf ⟨40,(888231482035473883,1350851717672992089),[f x3,g x269,g x89,f x765,g x962,f x686,g x65],[]⟩
theorem leaf2693_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2693 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2693_4096 2693 4096 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5 16 :=
  halves 5 16 (halves 5 32 (halves 5 64 (halves 5 128 (halves 5 256 (halves 5 512 (halves 5 1024 (leaf5_2048 iv bk) (leaf1029_2048 iv bk)) (leaf517_1024 iv bk)) (halves 261 512 (leaf261_1024 iv bk) (halves 773 1024 (leaf773_2048 iv bk) (leaf1797_2048 iv bk)))) (halves 133 256 (halves 133 512 (halves 133 1024 (leaf133_2048 iv bk) (leaf1157_2048 iv bk)) (halves 645 1024 (halves 645 2048 (leaf645_4096 iv bk) (leaf2693_4096 iv bk)) (leaf1669_2048 iv bk))) (halves 389 512 (leaf389_1024 iv bk) (leaf901_1024 iv bk)))) (leaf69_128 iv bk)) (halves 37 64 (halves 37 128 (halves 37 256 (leaf37_512 iv bk) (leaf293_512 iv bk)) (halves 165 256 (leaf165_512 iv bk) (leaf421_512 iv bk))) (halves 101 128 (leaf101_256 iv bk) (leaf229_256 iv bk)))) (halves 21 32 (leaf21_64 iv bk) (halves 53 64 (halves 53 128 (halves 53 256 (leaf53_512 iv bk) (leaf309_512 iv bk)) (leaf181_256 iv bk)) (halves 117 128 (halves 117 256 (leaf117_512 iv bk) (leaf373_512 iv bk)) (leaf245_256 iv bk))))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid026
