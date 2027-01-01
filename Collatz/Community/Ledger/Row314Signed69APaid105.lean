import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid105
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

private def w51_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (51,1024) 10 false
  let g := ticket (51,1024) 10 true
  .leaf ⟨38,(202295783089864975,4052555153018976267),[f x3,f x4,f x92,f x6,f x97,g x114,f x149,f x150,g x28],[]⟩
theorem leaf51_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 51 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w51_1024 51 1024 (by decide +kernel)

private def w179_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (179,4096) 12 false
  let g := ticket (179,4096) 12 true
  .leaf ⟨40,(531648882912927757,12157665459056928801),[f x3,f x4,f x823,g x824,f x240,g x825,f x826,f x827,g x828,g x246,f x37,g x36,g x418,f x56,f x829,f x830,f x120,g x121],[]⟩
theorem leaf179_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 179 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w179_4096 179 4096 (by decide +kernel)

private def w307_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (307,2048) 11 false
  let g := ticket (307,2048) 11 true
  .leaf ⟨39,(607717285672304521,4052555153018976267),[f x9,f x10,g x11,f x214,f x24,g x23,g x22,g x21,f x667,g x668,g x669,f x1134,f x130,f x66,g x65,f x37,g x36,g x418,g x111,f x56,g x142,f x515,f x101,g x102,g x28],[]⟩
theorem leaf307_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 307 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w307_2048 307 2048 (by decide +kernel)

private def w435_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (435,512) 9 false
  let g := ticket (435,512) 9 true
  .leaf ⟨37,(382667547882662461,450283905890997363),[f x355,g x356,f x357,f x358,f x131,f x130,f x66,g x65,f x37,g x36,f x56,f x359,g x360,f x361,g x362,g x363,g x364,g x365,g x28],[]⟩
theorem leaf435_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 435 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w435_512 435 512 (by decide +kernel)

private def w563_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (563,1024) 10 false
  let g := ticket (563,1024) 10 true
  .leaf ⟨38,(6685720078798059326,12157665459056928801),[f x3,f x4,f x92,g x118,g x132,g x133,g x422,f x72,g x71,f x46,f x503,g x504,f x274,f x359,g x360,f x361,g x362,g x363,g x364,g x365,g x28],[]⟩
theorem leaf563_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 563 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w563_1024 563 1024 (by decide +kernel)

private def w691_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (691,1024) 10 false
  let g := ticket (691,1024) 10 true
  .leaf ⟨38,(911714251242241714,1350851717672992089),[f x3,f x4,f x823,g x824,f x240,g x825,f x826,f x827,g x828,g x246,f x37,g x36,g x418,g x33,g x32,f x31,g x30,f x21,f x22,f x23,g x24,f x163,f x829,f x830,f x120,g x121],[]⟩
theorem leaf691_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 691 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w691_1024 691 1024 (by decide +kernel)

private def w819_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (819,8192) 13 false
  let g := ticket (819,8192) 13 true
  .leaf ⟨41,(405214018481762147,4052555153018976267),[f x3,f x4,f x92,g x118,f x60,g x59,g x58,f x6,f x97,g x114,f x1178,f x149,f x150,f x28],[]⟩
theorem leaf819_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 819 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w819_8192 819 8192 (by decide +kernel)

private def w1203_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1203,2048) 11 false
  let g := ticket (1203,2048) 11 true
  .leaf ⟨39,(2380710165118106638,4052555153018976267),[f x3,f x4,f x823,g x824,f x240,g x825,f x826,f x827,g x828,g x246,f x37,g x36,g x418,g x33,g x32,f x31,g x30,f x21,f x22,f x23,g x24,g x2,f x973,f x974,f x829,f x830,f x120,g x121],[]⟩
theorem leaf1203_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1203 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1203_2048 1203 2048 (by decide +kernel)

private def w1331_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1331,2048) 11 false
  let g := ticket (1331,2048) 11 true
  .leaf ⟨39,(7901984586545377964,12157665459056928801),[f x3,f x4,f x92,f x37,g x36,g x418,g x111,f x56,g x142,f x515,f x101,g x102,g x28],[]⟩
theorem leaf1331_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1331 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1331_2048 1331 2048 (by decide +kernel)

private def w1843_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1843,4096) 12 false
  let g := ticket (1843,4096) 12 true
  .leaf ⟨40,(1823566825218268361,4052555153018976267),[f x3,f x4,f x92,g x118,f x60,g x59,g x58,f x6,f x97,g x114,f x1178,f x149,f x150,g x28],[]⟩
theorem leaf1843_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1843 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1843_4096 1843 4096 (by decide +kernel)

private def w2227_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2227,4096) 12 false
  let g := ticket (2227,4096) 12 true
  .leaf ⟨40,(19831444837324176473,36472996377170786403),[f x3,f x4,f x823,g x824,f x240,g x825,f x826,f x827,g x828,g x5,f x131,f x176,g x177,f x56,f x829,f x830,f x120,g x121],[]⟩
theorem leaf2227_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2227 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2227_4096 2227 4096 (by decide +kernel)

private def w2867_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2867,4096) 12 false
  let g := ticket (2867,4096) 12 true
  .leaf ⟨40,(8510116840419037283,12157665459056928801),[f x3,f x4,f x92,g x118,f x60,g x59,g x58,f x6,g x77,f x14,f x15,f x853,g x28],[]⟩
theorem leaf2867_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2867 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2867_4096 2867 4096 (by decide +kernel)

private def w3891_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3891,4096) 12 false
  let g := ticket (3891,4096) 12 true
  .leaf ⟨40,(1283281467242585498,1350851717672992089),[f x3,f x4,f x92,g x118,f x60,g x59,g x58,f x6,f x97,g x114,f x149,f x150,f x28],[]⟩
theorem leaf3891_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3891 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3891_4096 3891 4096 (by decide +kernel)

private def w4915_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4915,8192) 13 false
  let g := ticket (4915,8192) 13 true
  .leaf ⟨41,(7294474784973750842,12157665459056928801),[f x3,f x4,f x92,g x118,f x60,g x59,g x58,f x6,f x97,g x114,f x149,f x150,g x28],[]⟩
theorem leaf4915_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4915 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4915_8192 4915 8192 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 51 128 :=
  halves 51 128 (halves 51 256 (halves 51 512 (leaf51_1024 iv bk) (leaf563_1024 iv bk)) (halves 307 512 (halves 307 1024 (leaf307_2048 iv bk) (leaf1331_2048 iv bk)) (halves 819 1024 (halves 819 2048 (halves 819 4096 (leaf819_8192 iv bk) (leaf4915_8192 iv bk)) (leaf2867_4096 iv bk)) (halves 1843 2048 (leaf1843_4096 iv bk) (leaf3891_4096 iv bk))))) (halves 179 256 (halves 179 512 (halves 179 1024 (halves 179 2048 (leaf179_4096 iv bk) (leaf2227_4096 iv bk)) (leaf1203_2048 iv bk)) (leaf691_1024 iv bk)) (leaf435_512 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid105
