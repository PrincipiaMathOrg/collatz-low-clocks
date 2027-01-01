import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid012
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

private def w2_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2,512) 9 false
  let g := ticket (2,512) 9 true
  .leaf ⟨37,(53686725456081611,12157665459056928801),[g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x450,g x477,f x37,g x40],[]⟩
theorem leaf2_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2_512 2 512 (by decide +kernel)

private def w66_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (66,2048) 11 false
  let g := ticket (66,2048) 11 true
  .leaf ⟨39,(393348726959549428,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x74,f x96,g x40],[]⟩
theorem leaf66_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 66 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w66_2048 66 2048 (by decide +kernel)

private def w130_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (130,1024) 10 false
  let g := ticket (130,1024) 10 true
  .leaf ⟨38,(4639654635330470717,36472996377170786403),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,f x9,f x708,g x709,f x710,g x711,g x40],[]⟩
theorem leaf130_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 130 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w130_1024 130 1024 (by decide +kernel)

private def w194_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (194,256) 8 false
  let g := ticket (194,256) 8 true
  .leaf ⟨36,(1025069171689428869,1350851717672992089),[g x48,f x60,f x61,f x62,g x63,f x37,g x40],[]⟩
theorem leaf194_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 194 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w194_256 194 256 (by decide +kernel)

private def w258_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (258,2048) 11 false
  let g := ticket (258,2048) 11 true
  .leaf ⟨39,(1533129863746136503,12157665459056928801),[g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x450,g x477,g x389,g x877,g x40],[]⟩
theorem leaf258_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 258 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w258_2048 258 2048 (by decide +kernel)

private def w322_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (322,512) 9 false
  let g := ticket (322,512) 9 true
  .leaf ⟨37,(7652227637366662112,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,f x9,g x40],[]⟩
theorem leaf322_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 322 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w322_512 322 512 (by decide +kernel)

private def w386_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (386,1024) 10 false
  let g := ticket (386,1024) 10 true
  .leaf ⟨38,(41273711188869501953,109418989131512359209),[g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x450,g x477,f x37,g x40],[]⟩
theorem leaf386_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 386 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w386_1024 386 1024 (by decide +kernel)

private def w578_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (578,16384) 14 false
  let g := ticket (578,16384) 14 true
  .leaf ⟨42,(429095636465472704,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25],[]⟩
theorem leaf578_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 578 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w578_16384 578 16384 (by decide +kernel)

private def w642_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (642,2048) 11 false
  let g := ticket (642,2048) 11 true
  .leaf ⟨39,(3812692137319310653,12157665459056928801),[g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x450,g x477,f x37,g x40],[]⟩
theorem leaf642_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 642 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w642_2048 642 2048 (by decide +kernel)

private def w770_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (770,2048) 11 false
  let g := ticket (770,2048) 11 true
  .leaf ⟨39,(1524182076170122901,4052555153018976267),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,f x33,f x183,f x10,g x11],[]⟩
theorem leaf770_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 770 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w770_2048 770 2048 (by decide +kernel)

private def w898_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (898,2048) 11 false
  let g := ticket (898,2048) 11 true
  .leaf ⟨39,(47991602877312840779,109418989131512359209),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,f x9,f x10,g x11],[]⟩
theorem leaf898_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 898 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w898_2048 898 2048 (by decide +kernel)

private def w1090_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1090,2048) 11 false
  let g := ticket (1090,2048) 11 true
  .leaf ⟨39,(19416544369464041486,36472996377170786403),[g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x7,f x6,f x5,g x269,f x37,f x122,f x39,f x96,g x40],[]⟩
theorem leaf1090_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1090 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1090_2048 1090 2048 (by decide +kernel)

private def w1282_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1282,2048) 11 false
  let g := ticket (1282,2048) 11 true
  .leaf ⟨39,(22835887779823802711,36472996377170786403),[g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x450,g x477,f x55,g x166,f x137],[]⟩
theorem leaf1282_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1282 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1282_2048 1282 2048 (by decide +kernel)

private def w1602_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1602,2048) 11 false
  let g := ticket (1602,2048) 11 true
  .leaf ⟨39,(9511597821252246029,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,g x407,g x408,f x58,f x33,f x96,g x40],[]⟩
theorem leaf1602_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1602 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1602_2048 1602 2048 (by decide +kernel)

private def w1666_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1666,8192) 13 false
  let g := ticket (1666,8192) 13 true
  .leaf ⟨41,(22255930950407493871,109418989131512359209),[g x48,f x60,f x61,f x62,g x63,f x193,g x194,f x335,g x336,g x514,f x33,f x10,g x11],[]⟩
theorem leaf1666_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1666 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1666_8192 1666 8192 (by decide +kernel)

private def w1794_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1794,2048) 11 false
  let g := ticket (1794,2048) 11 true
  .leaf ⟨39,(10651378958038833104,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,f x872,f x873,f x874,g x875,g x876,f x33,f x183,f x10,g x11],[]⟩
theorem leaf1794_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1794 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1794_2048 1794 2048 (by decide +kernel)

private def w1922_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1922,2048) 11 false
  let g := ticket (1922,2048) 11 true
  .leaf ⟨39,(34233699147689673461,36472996377170786403),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,g x215,f x708,g x864,f x865,g x40],[]⟩
theorem leaf1922_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1922 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1922_2048 1922 2048 (by decide +kernel)

private def w2626_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2626,4096) 12 false
  let g := ticket (2626,4096) 12 true
  .leaf ⟨40,(7795215275390355215,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x74,f x10,g x11],[]⟩
theorem leaf2626_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2626 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2626_4096 2626 4096 (by decide +kernel)

private def w3714_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3714,8192) 13 false
  let g := ticket (3714,8192) 13 true
  .leaf ⟨41,(16536892744428527891,36472996377170786403),[g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x450,g x477,g x136],[]⟩
theorem leaf3714_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3714 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3714_8192 3714 8192 (by decide +kernel)

private def w4674_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4674,16384) 14 false
  let g := ticket (4674,16384) 14 true
  .leaf ⟨42,(3468512001229704904,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,f x8,f x51,f x1042,f x707],[]⟩
theorem leaf4674_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4674 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4674_16384 4674 16384 (by decide +kernel)

private def w5762_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5762,8192) 13 false
  let g := ticket (5762,8192) 13 true
  .leaf ⟨41,(230896276548491020427,328256967394537077627),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,f x9,f x33,f x10,g x11],[]⟩
theorem leaf5762_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5762 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5762_8192 5762 8192 (by decide +kernel)

private def w7810_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7810,16384) 14 false
  let g := ticket (7810,16384) 14 true
  .leaf ⟨42,(52160086399520881639,109418989131512359209),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,f x986,g x1047,f x575,f x574,f x573,g x960,g x40],[]⟩
theorem leaf7810_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7810 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7810_16384 7810 16384 (by decide +kernel)

private def w8770_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (8770,16384) 14 false
  let g := ticket (8770,16384) 14 true
  .leaf ⟨42,(2169309455331312368,4052555153018976267),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,f x9,g x391,g x1044,g x1045,f x1035,g x1046],[]⟩
theorem leaf8770_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 8770 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w8770_16384 8770 16384 (by decide +kernel)

private def w12866_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (12866,16384) 14 false
  let g := ticket (12866,16384) 14 true
  .leaf ⟨42,(28642034192274507914,36472996377170786403),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,f x9,g x391,g x1044,g x1045,f x1035,g x1046,f x10,g x11],[]⟩
theorem leaf12866_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 12866 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w12866_16384 12866 16384 (by decide +kernel)

private def w16002_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (16002,32768) 15 false
  let g := ticket (16002,32768) 15 true
  .leaf ⟨43,(480913114343746775597,984770902183611232881),[g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x450,g x477,f x55,g x1049,f x935,g x339,f x33,f x10,g x11],[]⟩
theorem leaf16002_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 16002 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w16002_32768 16002 32768 (by decide +kernel)

private def w32386_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (32386,32768) 15 false
  let g := ticket (32386,32768) 15 true
  .leaf ⟨43,(324432855145184130679,328256967394537077627),[g x48,f x60,f x61,f x62,g x63,f x8,f x90,f x140,g x321,f x877,g x183,f x10,g x11],[]⟩
theorem leaf32386_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 32386 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w32386_32768 32386 32768 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2 64 :=
  halves 2 64 (halves 2 128 (halves 2 256 (leaf2_512 iv bk) (halves 258 512 (halves 258 1024 (leaf258_2048 iv bk) (leaf1282_2048 iv bk)) (halves 770 1024 (leaf770_2048 iv bk) (leaf1794_2048 iv bk)))) (halves 130 256 (halves 130 512 (leaf130_1024 iv bk) (halves 642 1024 (leaf642_2048 iv bk) (halves 1666 2048 (halves 1666 4096 (leaf1666_8192 iv bk) (leaf5762_8192 iv bk)) (halves 3714 4096 (leaf3714_8192 iv bk) (halves 7810 8192 (leaf7810_16384 iv bk) (halves 16002 16384 (leaf16002_32768 iv bk) (leaf32386_32768 iv bk))))))) (halves 386 512 (leaf386_1024 iv bk) (halves 898 1024 (leaf898_2048 iv bk) (leaf1922_2048 iv bk))))) (halves 66 128 (halves 66 256 (halves 66 512 (halves 66 1024 (leaf66_2048 iv bk) (leaf1090_2048 iv bk)) (halves 578 1024 (halves 578 2048 (halves 578 4096 (halves 578 8192 (leaf578_16384 iv bk) (leaf8770_16384 iv bk)) (halves 4674 8192 (leaf4674_16384 iv bk) (leaf12866_16384 iv bk))) (leaf2626_4096 iv bk)) (leaf1602_2048 iv bk))) (leaf322_512 iv bk)) (leaf194_256 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid012
