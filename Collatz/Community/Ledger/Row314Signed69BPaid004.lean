import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid004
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

private def w48_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (48,128) 7 false
  let g := ticket (48,128) 7 true
  .leaf ⟨35,(18863818626225968,50031545098999707),[f x50,f x75,f x76,f x77,f x78,g x79,f x80,g x81,f x82,g x83,g x84,g x8],[]⟩
theorem leaf48_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 48 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w48_128 48 128 (by decide +kernel)

private def w112_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (112,1024) 10 false
  let g := ticket (112,1024) 10 true
  .leaf ⟨38,(148093620218074649,1350851717672992089),[f x50,f x75,f x76,f x77,f x233,f x288,f x581,f x582,f x654,g x583,g x584,g x585,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,g x257,f x258,g x259,g x655,f x656,g x657,f x550,f x549,f x658,g x659,g x136,g x660,f x137],[]⟩
theorem leaf112_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 112 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w112_1024 112 1024 (by decide +kernel)

private def w240_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (240,1024) 10 false
  let g := ticket (240,1024) 10 true
  .leaf ⟨38,(105650028309066220,450283905890997363),[f x50,f x75,f x76,f x77,f x233,f x288,f x581,f x582,f x654,g x583,g x584,g x585,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,g x257,f x258,g x259,g x655,f x656,g x657,f x550,f x549,f x658,g x659,g x136,g x527,f x526,g x809],[]⟩
theorem leaf240_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 240 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w240_1024 240 1024 (by decide +kernel)

private def w368_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (368,2048) 11 false
  let g := ticket (368,2048) 11 true
  .leaf ⟨39,(728709824454484007,4052555153018976267),[f x50,f x75,f x76,f x77,f x233,f x288,f x581,f x582,f x654,g x583,g x584,g x585,f x860,f x618,f x617,f x616,f x615,f x620,g x621,f x922,g x107,g x108],[]⟩
theorem leaf368_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 368 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w368_2048 368 2048 (by decide +kernel)

private def w496_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (496,512) 9 false
  let g := ticket (496,512) 9 true
  .leaf ⟨37,(145480669854543707,150094635296999121),[f x50,f x75,f x76,f x77,f x233,f x288,f x581,f x582,f x654,g x583,g x584,g x585,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,g x257,f x258,g x259,g x655,f x656,g x657,f x550,f x549,f x658,g x659,g x136,g x660,f x137],[]⟩
theorem leaf496_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 496 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w496_512 496 512 (by decide +kernel)

private def w624_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (624,2048) 11 false
  let g := ticket (624,2048) 11 true
  .leaf ⟨39,(411759739527285347,1350851717672992089),[f x50,f x75,f x76,f x77,f x233,f x288,f x581,f x582,f x654,g x583,g x584,g x585,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,g x257,f x258,g x259,g x655,f x656,g x657,f x550,f x549,f x658,g x659,f x37,f x419,f x547,g x623],[]⟩
theorem leaf624_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 624 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w624_2048 624 2048 (by decide +kernel)

private def w752_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (752,2048) 11 false
  let g := ticket (752,2048) 11 true
  .leaf ⟨39,(1488563915645542058,4052555153018976267),[f x50,f x75,f x76,f x77,f x233,f x288,f x581,f x582,f x654,g x583,g x584,g x585,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,g x257,f x258,g x259,g x24,g x25,g x455,g x211,g x319,g x96,g x123,g x40],[]⟩
theorem leaf752_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 752 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w752_2048 752 2048 (by decide +kernel)

private def w880_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (880,2048) 11 false
  let g := ticket (880,2048) 11 true
  .leaf ⟨39,(5225545838127684221,12157665459056928801),[f x50,f x75,f x76,f x77,f x233,f x288,f x581,f x582,f x654,g x583,g x584,g x585,f x860,f x618,f x617,f x616,f x615,f x620,g x621,f x10,g x11],[]⟩
theorem leaf880_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 880 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w880_2048 880 2048 (by decide +kernel)

private def w1392_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1392,2048) 11 false
  let g := ticket (1392,2048) 11 true
  .leaf ⟨39,(918329133654657380,1350851717672992089),[f x50,f x75,f x76,f x77,f x233,f x288,f x581,f x582,f x654,g x583,g x584,g x585,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,g x257,f x258,g x259,g x655,f x656,g x657,f x550,f x549,f x658,g x659,f x37,f x38,g x39,f x666,f x547,g x623,f x922,g x107,g x108],[]⟩
theorem leaf1392_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1392 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1392_2048 1392 2048 (by decide +kernel)

private def w1648_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1648,2048) 11 false
  let g := ticket (1648,2048) 11 true
  .leaf ⟨39,(362395199454593797,450283905890997363),[f x50,f x75,f x76,f x77,f x233,f x288,f x581,f x582,f x654,g x583,g x584,g x585,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,g x257,f x258,g x259,g x24,g x25,f x54,g x53,g x551],[]⟩
theorem leaf1648_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1648 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1648_2048 1648 2048 (by decide +kernel)

private def w1776_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1776,2048) 11 false
  let g := ticket (1776,2048) 11 true
  .leaf ⟨39,(1171613830718343397,1350851717672992089),[f x50,f x75,f x76,f x77,f x233,f x288,f x581,f x582,f x654,g x583,g x584,g x585,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,g x257,f x258,g x259,g x24,g x25,g x455,g x211,g x319,g x11],[]⟩
theorem leaf1776_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1776 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1776_2048 1776 2048 (by decide +kernel)

private def w1904_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1904,2048) 11 false
  let g := ticket (1904,2048) 11 true
  .leaf ⟨39,(3768126189218716207,4052555153018976267),[f x50,f x75,f x76,f x77,f x233,f x288,f x581,f x582,f x654,g x583,g x584,g x585,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,g x257,f x258,g x259,g x24,g x25,f x10,g x11],[]⟩
theorem leaf1904_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1904 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1904_2048 1904 2048 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 48 64 :=
  halves 48 64 (leaf48_128 iv bk) (halves 112 128 (halves 112 256 (halves 112 512 (leaf112_1024 iv bk) (halves 624 1024 (leaf624_2048 iv bk) (leaf1648_2048 iv bk))) (halves 368 512 (halves 368 1024 (leaf368_2048 iv bk) (leaf1392_2048 iv bk)) (halves 880 1024 (leaf880_2048 iv bk) (leaf1904_2048 iv bk)))) (halves 240 256 (halves 240 512 (leaf240_1024 iv bk) (halves 752 1024 (leaf752_2048 iv bk) (leaf1776_2048 iv bk))) (leaf496_512 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid004
