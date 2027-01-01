import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid072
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

private def w86_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (86,4096) 12 false
  let g := ticket (86,4096) 12 true
  .leaf ⟨40,(255608138847426200,12157665459056928801),[f x43,g x29,f x21,f x22,f x23,g x24,f x18],[]⟩
theorem leaf86_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 86 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w86_4096 86 4096 (by decide +kernel)

private def w342_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (342,4096) 12 false
  let g := ticket (342,4096) 12 true
  .leaf ⟨40,(1015462230038484250,12157665459056928801),[f x43,g x29,g x0,f x456,g x457,g x57,f x888],[]⟩
theorem leaf342_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 342 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w342_4096 342 4096 (by decide +kernel)

private def w598_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (598,1024) 10 false
  let g := ticket (598,1024) 10 true
  .leaf ⟨38,(7101265284918169199,12157665459056928801),[f x43,g x29,f x21,f x22,f x23,g x24,f x556,f x557,g x558,g x57,f x559,g x560,f x157],[]⟩
theorem leaf598_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 598 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w598_1024 598 1024 (by decide +kernel)

private def w854_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (854,1024) 10 false
  let g := ticket (854,1024) 10 true
  .leaf ⟨38,(1126742405520266822,1350851717672992089),[f x43,g x29,g x0,f x456,g x457,f x18],[]⟩
theorem leaf854_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 854 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w854_1024 854 1024 (by decide +kernel)

private def w1110_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1110,32768) 15 false
  let g := ticket (1110,32768) 15 true
  .leaf ⟨43,(411878062951457300,12157665459056928801),[f x43,g x29,f x77,f x460,g x70,g x998,g x91],[]⟩
theorem leaf1110_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1110 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1110_32768 1110 32768 (by decide +kernel)

private def w1366_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1366,2048) 11 false
  let g := ticket (1366,2048) 11 true
  .leaf ⟨39,(2703252396535144300,4052555153018976267),[f x43,g x29,g x0,f x456,g x457,g x57,f x559,g x560,f x169,f x120,g x121],[]⟩
theorem leaf1366_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1366 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1366_2048 1366 2048 (by decide +kernel)

private def w2134_65536 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2134,65536) 16 false
  let g := ticket (2134,65536) 16 true
  .leaf ⟨44,(395902554273493163,12157665459056928801),[f x43,f x44,f x45,f x1448,f x324,g x323,f x1449,f x1450,f x712,g x713,g x544,g x545,f x503,f x887,f x504,f x941,g x940,g x2,f x18],[]⟩
theorem leaf2134_65536 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2134 65536 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2134_65536 2134 65536 (by decide +kernel)

private def w2390_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2390,4096) 12 false
  let g := ticket (2390,4096) 12 true
  .leaf ⟨40,(21282884878700845952,36472996377170786403),[f x43,g x29,f x14,f x16],[]⟩
theorem leaf2390_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2390 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2390_4096 2390 4096 (by decide +kernel)

private def w3158_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3158,4096) 12 false
  let g := ticket (3158,4096) 12 true
  .leaf ⟨40,(28121571699420368402,36472996377170786403),[f x43,f x44,f x45,f x1448,f x324,g x323,f x1449,f x1450,f x712,g x713,g x441,f x1016,f x443,f x1451,g x1452,g x167,g x139,f x467,f x6,g x1453,g x1454,g x121],[]⟩
theorem leaf3158_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3158 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3158_4096 3158 4096 (by decide +kernel)

private def w5206_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5206,8192) 13 false
  let g := ticket (5206,8192) 13 true
  .leaf ⟨41,(23179034944002880802,36472996377170786403),[f x43,g x29,f x21,f x22,f x23,g x24,f x6,g x1453,g x1454,g x121],[]⟩
theorem leaf5206_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5206 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5206_8192 5206 8192 (by decide +kernel)

private def w6230_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6230,16384) 14 false
  let g := ticket (6230,16384) 14 true
  .leaf ⟨42,(13869079745574614552,36472996377170786403),[f x43,g x29,f x667,g x668,g x669,g x709,f x852,f x130,g x131,f x211,g x620,f x1531,f x18],[]⟩
theorem leaf6230_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6230 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6230_16384 6230 16384 (by decide +kernel)

private def w9302_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (9302,16384) 14 false
  let g := ticket (9302,16384) 14 true
  .leaf ⟨42,(20707766566294137002,36472996377170786403),[f x43,g x29,g x0,f x1029,f x164,g x163,g x664,f x6,g x1453,g x1454,g x121],[]⟩
theorem leaf9302_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 9302 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w9302_16384 9302 16384 (by decide +kernel)

private def w10326_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (10326,16384) 14 false
  let g := ticket (10326,16384) 14 true
  .leaf ⟨42,(7662442946622437051,12157665459056928801),[f x43,g x29,f x667,g x668,g x669,g x709,f x852,f x130,g x131,g x1660,g x1661,g x1662,g x1034,f x18],[]⟩
theorem leaf10326_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 10326 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w10326_16384 10326 16384 (by decide +kernel)

private def w14422_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (14422,32768) 15 false
  let g := ticket (14422,32768) 15 true
  .leaf ⟨43,(16052788967080003877,36472996377170786403),[f x43,g x29,f x667,g x668,g x669,g x709,f x852,f x130,g x131,g x1660,g x1661,g x1662,g x1034,f x18],[]⟩
theorem leaf14422_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 14422 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w14422_32768 14422 32768 (by decide +kernel)

private def w17494_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (17494,32768) 15 false
  let g := ticket (17494,32768) 15 true
  .leaf ⟨43,(19472132377439765102,36472996377170786403),[f x43,g x29,f x21,f x22,f x23,g x24,g x139,f x140,f x1029,f x164,g x163,g x664,f x6,g x1453,g x1454,g x121],[]⟩
theorem leaf17494_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 17494 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w17494_32768 17494 32768 (by decide +kernel)

private def w18518_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (18518,32768) 15 false
  let g := ticket (18518,32768) 15 true
  .leaf ⟨43,(6870637838075450726,12157665459056928801),[f x43,f x44,f x45,f x1448,f x324,g x323,f x1449,f x1450,f x712,g x713,g x441,f x1016,f x443,f x1451,g x1452,f x18],[]⟩
theorem leaf18518_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 18518 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w18518_32768 18518 32768 (by decide +kernel)

private def w30806_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (30806,32768) 15 false
  let g := ticket (30806,32768) 15 true
  .leaf ⟨43,(11429762385221799026,12157665459056928801),[f x43,g x29,g x0,g x2,f x18],[]⟩
theorem leaf30806_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 30806 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w30806_32768 30806 32768 (by decide +kernel)

private def w34902_65536 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (34902,65536) 16 false
  let g := ticket (34902,65536) 16 true
  .leaf ⟨44,(2158245094600652521,4052555153018976267),[f x43,f x44,f x45,f x1448,f x324,g x323,f x1449,f x1450,f x712,g x713,f x30,g x31,f x32,f x33,f x55,f x56,f x18],[]⟩
theorem leaf34902_65536 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 34902 65536 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w34902_65536 34902 65536 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 86 256 :=
  halves 86 256 (halves 86 512 (halves 86 1024 (halves 86 2048 (leaf86_4096 iv bk) (halves 2134 4096 (halves 2134 8192 (halves 2134 16384 (halves 2134 32768 (leaf2134_65536 iv bk) (leaf34902_65536 iv bk)) (leaf18518_32768 iv bk)) (leaf10326_16384 iv bk)) (halves 6230 8192 (leaf6230_16384 iv bk) (halves 14422 16384 (leaf14422_32768 iv bk) (leaf30806_32768 iv bk))))) (halves 1110 2048 (halves 1110 4096 (halves 1110 8192 (halves 1110 16384 (leaf1110_32768 iv bk) (leaf17494_32768 iv bk)) (leaf9302_16384 iv bk)) (leaf5206_8192 iv bk)) (leaf3158_4096 iv bk))) (leaf598_1024 iv bk)) (halves 342 512 (halves 342 1024 (halves 342 2048 (leaf342_4096 iv bk) (leaf2390_4096 iv bk)) (leaf1366_2048 iv bk)) (leaf854_1024 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid072
