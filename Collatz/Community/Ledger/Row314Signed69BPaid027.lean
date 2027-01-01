import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid027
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

private def w13_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (13,512) 9 false
  let g := ticket (13,512) 9 true
  .leaf ⟨37,(1295829503304559,50031545098999707),[f x3,g x5,g x6,g x7,g x24,g x74,g x69],[]⟩
theorem leaf13_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 13 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w13_512 13 512 (by decide +kernel)

private def w45_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (45,512) 9 false
  let g := ticket (45,512) 9 true
  .leaf ⟨37,(39805209647928368,450283905890997363),[f x3,g x270,f x182,g x8,f x331,f x332],[]⟩
theorem leaf45_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 45 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w45_512 45 512 (by decide +kernel)

private def w77_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (77,512) 9 false
  let g := ticket (77,512) 9 true
  .leaf ⟨37,(67947953766115702,450283905890997363),[f x3,g x396,f x397,g x398,g x399,g x400],[]⟩
theorem leaf77_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 77 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w77_512 77 512 (by decide +kernel)

private def w109_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (109,2048) 11 false
  let g := ticket (109,2048) 11 true
  .leaf ⟨39,(889728684113917,16677181699666569),[g x196,g x808,g x89,f x60,f x61,f x62,g x63,f x142,g x9,f x10,g x11],[]⟩
theorem leaf109_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 109 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w109_2048 109 2048 (by decide +kernel)

private def w141_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (141,1024) 10 false
  let g := ticket (141,1024) 10 true
  .leaf ⟨38,(186350163003735560,1350851717672992089),[f x3,g x5,g x6,g x7,g x24,g x74,g x69],[]⟩
theorem leaf141_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 141 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w141_1024 141 1024 (by decide +kernel)

private def w173_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (173,1024) 10 false
  let g := ticket (173,1024) 10 true
  .leaf ⟨38,(76188093060338855,450283905890997363),[f x3,g x269],[]⟩
theorem leaf173_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 173 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w173_1024 173 1024 (by decide +kernel)

private def w205_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (205,512) 9 false
  let g := ticket (205,512) 9 true
  .leaf ⟨37,(180518930238865043,450283905890997363),[g x109,f x394,g x141,f x10,g x11],[]⟩
theorem leaf205_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 205 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w205_512 205 512 (by decide +kernel)

private def w237_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (237,512) 9 false
  let g := ticket (237,512) 9 true
  .leaf ⟨37,(23184630484116931,50031545098999707),[g x2,g x26,g x451,f x44,g x452,f x43,f x8,f x140,f x195,f x194,g x193,f x321],[]⟩
theorem leaf237_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 237 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w237_512 237 512 (by decide +kernel)

private def w269_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (269,512) 9 false
  let g := ticket (269,512) 9 true
  .leaf ⟨37,(78934806158413238,150094635296999121),[f x3,g x5,g x6,g x7,g x174,g x388],[]⟩
theorem leaf269_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 269 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w269_512 269 512 (by decide +kernel)

private def w301_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (301,1024) 10 false
  let g := ticket (301,1024) 10 true
  .leaf ⟨38,(132473581296713525,450283905890997363),[f x3,g x270,f x182,g x655,f x656,g x657,f x443,g x442],[]⟩
theorem leaf301_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 301 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w301_1024 301 1024 (by decide +kernel)

private def w333_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (333,2048) 11 false
  let g := ticket (333,2048) 11 true
  .leaf ⟨39,(1978356870303397091,12157665459056928801),[f x3,g x5,g x6,g x7,f x97,g x98,g x99,f x100,f x101,f x102,f x103,f x524,g x811,f x128,f x129,f x130,f x8,g x812,g x813,g x814,g x815,f x816,f x817,f x818,g x819,g x247,g x248,f x77,f x233,g x820,g x821,f x822,f x491,g x490,f x823,f x824,g x314,g x315,f x66,f x67,g x68,f x765,g x962,g x963,g x964,f x965,g x966,g x967,f x968,f x969,g x970,g x971,f x621,g x972,f x973,f x385,g x974,f x975,f x976,g x977,g x978,f x397,g x398,g x399,g x400],[]⟩
theorem leaf333_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 333 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w333_2048 333 2048 (by decide +kernel)

private def w365_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (365,512) 9 false
  let g := ticket (365,512) 9 true
  .leaf ⟨37,(35692516758866858,50031545098999707),[f x3,g x5,g x6,g x7,f x181,f x422,g x156,f x423,g x424],[]⟩
theorem leaf365_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 365 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w365_512 365 512 (by decide +kernel)

private def w397_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (397,2048) 11 false
  .leaf ⟨39,(87343848736997264,450283905890997363),[f x89],[]⟩
theorem leaf397_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 397 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w397_2048 397 2048 (by decide +kernel)

private def w429_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (429,1024) 10 false
  let g := ticket (429,1024) 10 true
  .leaf ⟨38,(62919689844362732,150094635296999121),[f x668,g x669,f x670,g x671,g x672],[]⟩
theorem leaf429_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 429 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w429_1024 429 1024 (by decide +kernel)

private def w461_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (461,1024) 10 false
  let g := ticket (461,1024) 10 true
  .leaf ⟨38,(67610147197393954,150094635296999121),[f x3,g x396,f x397,g x398,g x399,g x400],[]⟩
theorem leaf461_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 461 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w461_1024 461 1024 (by decide +kernel)

private def w493_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (493,512) 9 false
  .leaf ⟨37,(144601209100850354,150094635296999121),[f x3],[]⟩
theorem leaf493_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 493 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w493_512 493 512 (by decide +kernel)

private def w621_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (621,1024) 10 false
  let g := ticket (621,1024) 10 true
  .leaf ⟨38,(30354144654183356,50031545098999707),[g x2,g x26,g x451,f x44,g x452,f x43],[]⟩
theorem leaf621_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 621 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w621_1024 621 1024 (by decide +kernel)

private def w653_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (653,4096) 12 false
  let g := ticket (653,4096) 12 true
  .leaf ⟨40,(71814668486685967,450283905890997363),[f x3,g x5,g x6,g x7,g x24,g x25,f x277,f x278,g x9,f x10,g x11],[]⟩
theorem leaf653_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 653 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w653_4096 653 4096 (by decide +kernel)

private def w685_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (685,1024) 10 false
  let g := ticket (685,1024) 10 true
  .leaf ⟨38,(100443348668612512,150094635296999121),[f x3,g x270,f x182,f x8,g x389,g x390,f x443,g x442],[]⟩
theorem leaf685_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 685 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w685_1024 685 1024 (by decide +kernel)

private def w813_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (813,2048) 11 false
  let g := ticket (813,2048) 11 true
  .leaf ⟨39,(59602589040368701,150094635296999121),[f x3,g x5,g x6,g x7,f x450,g x835,g x836,f x721,g x720],[]⟩
theorem leaf813_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 813 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w813_2048 813 2048 (by decide +kernel)

private def w845_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (845,1024) 10 false
  let g := ticket (845,1024) 10 true
  .leaf ⟨38,(1115060718903917620,1350851717672992089),[f x3,g x5,g x6,g x7,f x97,g x98,g x99,f x100,f x101,f x102,f x103,f x524,g x811,f x128,f x129,f x130,f x8,g x812,g x813,g x814,g x815,f x816,f x817,f x818,g x819,g x247,g x248,f x77,f x233,g x820,g x821,f x822,f x491,g x490,f x823,f x824,g x314,g x315,f x66,f x67,g x68,f x89,f x808,f x680],[]⟩
theorem leaf845_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 845 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w845_1024 845 1024 (by decide +kernel)

private def w909_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (909,1024) 10 false
  let g := ticket (909,1024) 10 true
  .leaf ⟨38,(399829650419493209,450283905890997363),[f x3,g x5,g x6,g x7,g x24,g x25,g x39,g x108],[]⟩
theorem leaf909_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 909 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w909_1024 909 1024 (by decide +kernel)

private def w941_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (941,2048) 11 false
  let g := ticket (941,2048) 11 true
  .leaf ⟨39,(22994501248810382,50031545098999707),[f x3,g x269,f x37,f x38,f x810,g x40],[]⟩
theorem leaf941_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 941 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w941_2048 941 2048 (by decide +kernel)

private def w973_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (973,1024) 10 false
  let g := ticket (973,1024) 10 true
  .leaf ⟨38,(427972394537680544,450283905890997363),[g x109,f x394,g x141,f x397,g x398,g x399,g x400],[]⟩
theorem leaf973_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 973 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w973_1024 973 1024 (by decide +kernel)

private def w1133_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1133,2048) 11 false
  let g := ticket (1133,2048) 11 true
  .leaf ⟨39,(27684958601841605,50031545098999707),[g x2,g x26,g x451,f x44,g x452,f x43,f x8,g x217],[]⟩
theorem leaf1133_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1133 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1133_2048 1133 2048 (by decide +kernel)

private def w1357_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1357,2048) 11 false
  let g := ticket (1357,2048) 11 true
  .leaf ⟨39,(2685729866610620497,4052555153018976267),[f x3,g x5,g x6,g x7,f x97,g x98,g x99,f x100,f x101,f x102,f x103,f x524,g x811,f x128,f x129,f x130,f x8,f x397,g x398,g x399,g x400],[]⟩
theorem leaf1357_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1357 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1357_2048 1357 2048 (by decide +kernel)

private def w1421_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1421,2048) 11 false
  let g := ticket (1421,2048) 11 true
  .leaf ⟨39,(104161933894165315,150094635296999121),[f x826,g x827,f x53,g x54,g x39,g x108],[]⟩
theorem leaf1421_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1421 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1421_2048 1421 2048 (by decide +kernel)

private def w1677_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1677,2048) 11 false
  let g := ticket (1677,2048) 11 true
  .leaf ⟨39,(1106313869756611847,1350851717672992089),[g x109,g x499,f x828,g x110,f x10,g x11],[]⟩
theorem leaf1677_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1677 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1677_2048 1677 2048 (by decide +kernel)

private def w1837_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1837,2048) 11 false
  .leaf ⟨39,(403949720066604785,450283905890997363),[f x3],[]⟩
theorem leaf1837_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1837 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1837_2048 1837 2048 (by decide +kernel)

private def w1965_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1965,2048) 11 false
  let g := ticket (1965,2048) 11 true
  .leaf ⟨39,(144030821394930707,150094635296999121),[f x3,g x270],[]⟩
theorem leaf1965_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1965 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1965_2048 1965 2048 (by decide +kernel)

private def w2701_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2701,4096) 12 false
  let g := ticket (2701,4096) 12 true
  .leaf ⟨40,(890869864296553946,1350851717672992089),[f x3,g x5,g x6,g x7,g x24,g x25,g x408,f x277,f x278,g x9,f x10,g x11],[]⟩
theorem leaf2701_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2701 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2701_4096 2701 4096 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 13 32 :=
  halves 13 32 (halves 13 64 (halves 13 128 (halves 13 256 (leaf13_512 iv bk) (leaf269_512 iv bk)) (halves 141 256 (halves 141 512 (leaf141_1024 iv bk) (halves 653 1024 (halves 653 2048 (leaf653_4096 iv bk) (leaf2701_4096 iv bk)) (leaf1677_2048 iv bk))) (halves 397 512 (halves 397 1024 (leaf397_2048 iv bk) (leaf1421_2048 iv bk)) (leaf909_1024 iv bk)))) (halves 77 128 (halves 77 256 (leaf77_512 iv bk) (halves 333 512 (halves 333 1024 (leaf333_2048 iv bk) (leaf1357_2048 iv bk)) (leaf845_1024 iv bk))) (halves 205 256 (leaf205_512 iv bk) (halves 461 512 (leaf461_1024 iv bk) (leaf973_1024 iv bk))))) (halves 45 64 (halves 45 128 (halves 45 256 (leaf45_512 iv bk) (halves 301 512 (leaf301_1024 iv bk) (halves 813 1024 (leaf813_2048 iv bk) (leaf1837_2048 iv bk)))) (halves 173 256 (halves 173 512 (leaf173_1024 iv bk) (leaf685_1024 iv bk)) (halves 429 512 (leaf429_1024 iv bk) (halves 941 1024 (leaf941_2048 iv bk) (leaf1965_2048 iv bk))))) (halves 109 128 (halves 109 256 (halves 109 512 (halves 109 1024 (leaf109_2048 iv bk) (leaf1133_2048 iv bk)) (leaf621_1024 iv bk)) (leaf365_512 iv bk)) (halves 237 256 (leaf237_512 iv bk) (leaf493_512 iv bk))))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid027
