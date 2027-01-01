import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid007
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

private def w4_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4,2048) 11 false
  let g := ticket (4,2048) 11 true
  .leaf ⟨39,(2810489059875632,1350851717672992089),[f x12,g x625,f x626,f x627,f x628,g x629,f x434,f x630,g x152,f x89,f x140,g x321,f x440,f x866],[]⟩
theorem leaf4_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4_2048 4 2048 (by decide +kernel)

private def w132_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (132,1024) 10 false
  let g := ticket (132,1024) 10 true
  .leaf ⟨38,(174477442828875275,1350851717672992089),[f x50,f x241,f x128,f x129,f x749,f x750,g x751,g x752,g x192,g x451,g x406,f x90,f x661,g x449,f x4,g x5,g x6,g x7,g x24,g x25],[]⟩
theorem leaf132_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 132 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w132_1024 132 1024 (by decide +kernel)

private def w260_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (260,512) 9 false
  let g := ticket (260,512) 9 true
  .leaf ⟨37,(228889271691999524,450283905890997363),[f x12,g x625,f x626,f x627,f x628,g x629,f x434,f x630,g x152,f x232,f x231,f x204,g x203,f x84,f x83,g x82,f x81,f x596,f x66,f x67,g x68,f x3,f x4,g x5,g x6,g x7,g x24,g x25],[]⟩
theorem leaf260_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 260 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w260_512 260 512 (by decide +kernel)

private def w388_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (388,2048) 11 false
  let g := ticket (388,2048) 11 true
  .leaf ⟨39,(768285558370684946,4052555153018976267),[f x217,g x151,g x24,g x25],[]⟩
theorem leaf388_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 388 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w388_2048 388 2048 (by decide +kernel)

private def w516_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (516,1024) 10 false
  let g := ticket (516,1024) 10 true
  .leaf ⟨38,(2043140510868741926,4052555153018976267),[f x12,g x625,f x626,f x627,f x628,g x629,f x434,f x630,g x152,f x232,f x231,f x204,g x203,f x84,f x83,g x82,f x81,f x596,f x66,f x67,g x68,f x3,f x4,g x5,g x6,g x7,g x144,g x145,f x37,f x38,f x485,g x547,g x108],[]⟩
theorem leaf516_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 516 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w516_1024 516 1024 (by decide +kernel)

private def w644_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (644,4096) 12 false
  let g := ticket (644,4096) 12 true
  .leaf ⟨40,(5736847286241256409,36472996377170786403),[g x676,g x472,f x693,g x1017,f x1018,f x1019,g x1020,f x434,f x630,g x152,f x89,f x48,f x84,f x83,g x82,f x81,f x596,f x66,f x67,g x68,f x3,f x4,g x5,g x6,g x7,g x144,g x145,f x689,f x690,g x414],[]⟩
theorem leaf644_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 644 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w644_4096 644 4096 (by decide +kernel)

private def w900_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (900,1024) 10 false
  let g := ticket (900,1024) 10 true
  .leaf ⟨38,(10688546079752574077,12157665459056928801),[f x217,g x151,g x24,g x25,g x455,f x687,g x408,f x10,g x11],[]⟩
theorem leaf900_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 900 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w900_1024 900 1024 (by decide +kernel)

private def w1028_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1028,4096) 12 false
  let g := ticket (1028,4096) 12 true
  .leaf ⟨40,(1017354521844557515,4052555153018976267),[f x12,g x625,f x626,f x627,f x628,g x629,f x434,f x630,g x152,f x89,f x140,g x321,f x440,g x557,f x558],[]⟩
theorem leaf1028_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1028 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1028_4096 1028 4096 (by decide +kernel)

private def w1412_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1412,2048) 11 false
  let g := ticket (1412,2048) 11 true
  .leaf ⟨39,(8383689404640519239,12157665459056928801),[f x217,g x151,f x7,f x6,f x5,g x4,g x3,f x68,g x67,g x66,g x596,g x81,f x82,g x83,g x84,f x48,f x140,g x321,f x193,g x194,f x334,f x940,f x941,f x942,f x943,g x944],[]⟩
theorem leaf1412_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1412 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1412_2048 1412 2048 (by decide +kernel)

private def w1668_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1668,4096) 12 false
  let g := ticket (1668,4096) 12 true
  .leaf ⟨40,(4951698793511317670,12157665459056928801),[g x676,g x472,f x693,g x1017,f x1018,f x1019,g x1020,f x434,f x630,g x152,f x89,f x48,f x84,f x83,g x82,f x81,f x596,f x66,f x67,g x68,f x3,f x4,g x5,g x6,g x7,g x24,g x25,f x692,g x123,g x40],[]⟩
theorem leaf1668_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1668 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1668_4096 1668 4096 (by decide +kernel)

private def w2692_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2692,4096) 12 false
  let g := ticket (2692,4096) 12 true
  .leaf ⟨40,(7991115158275549870,12157665459056928801),[g x676,g x472,f x693,g x1017,f x1018,f x1019,g x1020,f x434,f x630,g x152,f x89,f x48,f x84,f x83,g x82,f x81,f x596,f x66,f x67,g x68,f x60,f x61,f x62,g x63,g x123,g x40],[]⟩
theorem leaf2692_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2692 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2692_4096 2692 4096 (by decide +kernel)

private def w3076_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3076,8192) 13 false
  let g := ticket (3076,8192) 13 true
  .leaf ⟨41,(4565448147531068473,12157665459056928801),[f x12,g x625,f x626,f x627,f x628,g x629,f x434,f x630,g x152,f x232,f x231,f x204,g x203,f x84,f x83,g x82,f x81,f x596,f x66,f x67,g x68,f x3,f x4,g x5,g x6,g x7,g x24,g x25,f x33,f x10,g x11],[]⟩
theorem leaf3076_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3076 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3076_8192 3076 8192 (by decide +kernel)

private def w3716_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3716,8192) 13 false
  let g := ticket (3716,8192) 13 true
  .leaf ⟨41,(1838421920506630345,4052555153018976267),[g x676,g x472,f x693,g x1017,f x1018,f x1019,g x1020,f x434,f x630,g x152,f x89,f x48,f x84,f x83,g x82,f x81,f x596,f x66,f x67,g x68,f x3,f x4,g x5,g x6,g x7,g x8,g x9,f x623,g x1036,g x487],[]⟩
theorem leaf3716_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3716 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3716_8192 3716 8192 (by decide +kernel)

private def w7172_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7172,8192) 13 false
  let g := ticket (7172,8192) 13 true
  .leaf ⟨41,(31932842631178598621,36472996377170786403),[f x12,g x625,f x626,f x627,f x628,g x629,f x434,f x630,g x152,f x232,f x231,f x204,g x203,f x84,f x83,g x82,f x81,f x596,f x66,f x67,g x68,f x60,f x61,f x62,g x63,g x108],[]⟩
theorem leaf7172_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7172 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7172_8192 7172 8192 (by decide +kernel)

private def w7812_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7812,8192) 13 false
  let g := ticket (7812,8192) 13 true
  .leaf ⟨41,(11594098491048355436,12157665459056928801),[g x676,g x472,f x693,g x1017,f x1018,f x1019,g x1020,f x434,f x630,g x152,f x89,f x48,f x84,f x83,g x82,f x81,f x596,f x66,f x67,g x68,f x60,f x61,f x62,g x63,g x123,g x40],[]⟩
theorem leaf7812_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7812 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7812_8192 7812 8192 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4 128 :=
  halves 4 128 (halves 4 256 (halves 4 512 (halves 4 1024 (leaf4_2048 iv bk) (halves 1028 2048 (leaf1028_4096 iv bk) (halves 3076 4096 (leaf3076_8192 iv bk) (leaf7172_8192 iv bk)))) (leaf516_1024 iv bk)) (leaf260_512 iv bk)) (halves 132 256 (halves 132 512 (leaf132_1024 iv bk) (halves 644 1024 (halves 644 2048 (leaf644_4096 iv bk) (leaf2692_4096 iv bk)) (halves 1668 2048 (leaf1668_4096 iv bk) (halves 3716 4096 (leaf3716_8192 iv bk) (leaf7812_8192 iv bk))))) (halves 388 512 (halves 388 1024 (leaf388_2048 iv bk) (leaf1412_2048 iv bk)) (leaf900_1024 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid007
