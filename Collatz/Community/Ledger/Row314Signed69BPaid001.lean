import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid001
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

private def w64_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (64,512) 9 false
  let g := ticket (64,512) 9 true
  .leaf ⟨37,(508634675712918863,4052555153018976267),[f x50,f x562,g x563,g x564,f x565,g x36,g x35,f x34,g x48,f x60,f x61,f x62,g x63,f x202,f x201,f x566,f x567,g x568,f x37,f x105,g x108],[]⟩
theorem leaf64_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 64 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w64_512 64 512 (by decide +kernel)

private def w192_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (192,256) 8 false
  let g := ticket (192,256) 8 true
  .leaf ⟨36,(338171880881702873,450283905890997363),[f x42,f x43,f x382,g x274,g x383,g x384,f x272,f x271,f x385,g x386,g x387,f x109,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x7,f x6,f x5,g x174,g x388,g x389,g x390,f x391,f x8,g x24,g x25],[]⟩
theorem leaf192_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 192 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w192_256 192 256 (by decide +kernel)

private def w320_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (320,8192) 13 false
  let g := ticket (320,8192) 13 true
  .leaf ⟨41,(475296047291701313,12157665459056928801),[f x50,f x562,g x563,f x564,f x565,g x36,g x35,f x34,g x48,g x230,g x924,g x925,f x926,f x927,f x928,g x929,g x8,f x202,f x201,f x566,f x567,g x568,f x37,f x105,g x108],[]⟩
theorem leaf320_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 320 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w320_8192 320 8192 (by decide +kernel)

private def w832_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (832,2048) 11 false
  let g := ticket (832,2048) 11 true
  .leaf ⟨39,(1646866851310345816,4052555153018976267),[f x302,f x886,g x44,g x182,f x887,g x888,g x389,g x390,g x622,f x202,f x201,f x566,f x567,g x568,f x37,f x105,g x108],[]⟩
theorem leaf832_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 832 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w832_2048 832 2048 (by decide +kernel)

private def w1344_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1344,2048) 11 false
  let g := ticket (1344,2048) 11 true
  .leaf ⟨39,(2660005639565089883,4052555153018976267),[f x50,f x562,g x563,f x564,f x565,g x36,g x35,f x34,g x48,g x230,g x924,g x925,f x926,f x927,f x928,g x929,g x24,g x25,g x455,f x33,f x10,g x11],[]⟩
theorem leaf1344_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1344 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1344_2048 1344 2048 (by decide +kernel)

private def w1856_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1856,2048) 11 false
  let g := ticket (1856,2048) 11 true
  .leaf ⟨39,(11019433283459501849,12157665459056928801),[f x302,f x886,g x44,f x382,g x274,g x383,g x384,f x272,f x271,f x385,g x386,g x387,f x109,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x7,f x6,f x5,f x140,f x195,f x678,g x679,f x37,f x105,g x108],[]⟩
theorem leaf1856_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1856 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1856_2048 1856 2048 (by decide +kernel)

private def w2368_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2368,4096) 12 false
  let g := ticket (2368,4096) 12 true
  .leaf ⟨40,(781047202679096336,1350851717672992089),[f x50,f x562,g x563,f x564,f x565,g x36,g x35,f x34,g x48,g x230,g x924,g x925,f x926,f x927,f x928,g x929,g x655,g x1021,g x657,g x622,f x202,f x201,f x566,f x567,g x568,f x37,f x105,g x108],[]⟩
theorem leaf2368_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2368 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2368_4096 2368 4096 (by decide +kernel)

private def w4416_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4416,8192) 13 false
  let g := ticket (4416,8192) 13 true
  .leaf ⟨41,(2184709592273388571,4052555153018976267),[f x50,f x562,g x563,f x564,f x565,g x36,g x35,f x34,g x48,g x230,g x924,g x925,f x926,f x927,f x928,g x929,g x8,g x391,f x567,g x568,f x37,f x105,g x108],[]⟩
theorem leaf4416_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4416 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4416_8192 4416 8192 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 64 128 :=
  halves 64 128 (halves 64 256 (leaf64_512 iv bk) (halves 320 512 (halves 320 1024 (halves 320 2048 (halves 320 4096 (leaf320_8192 iv bk) (leaf4416_8192 iv bk)) (leaf2368_4096 iv bk)) (leaf1344_2048 iv bk)) (halves 832 1024 (leaf832_2048 iv bk) (leaf1856_2048 iv bk)))) (leaf192_256 iv bk)

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid001
