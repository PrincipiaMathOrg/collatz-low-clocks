import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid010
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
open Row314Signed69CPaidCore
open Row314Signed69COffers

private def w4_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4,2048) 11 false
  let g := ticket (4,2048) 11 true
  .leaf ⟨44,(2005773126243286502,984770902183611232881),[g x0,g x74,f x75,g x12,g x91,f x1,g x2,g x3,g x4],[]⟩
theorem leaf4_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4_2048 4 2048 (by decide +kernel)

private def w68_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (68,2048) 11 false
  let g := ticket (68,2048) 11 true
  .leaf ⟨44,(32779863819481137529,984770902183611232881),[g x0,f x16,g x129,g x18,f x37,g x33],[]⟩
theorem leaf68_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 68 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w68_2048 68 2048 (by decide +kernel)

private def w132_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (132,256) 8 false
  let g := ticket (132,256) 8 true
  .leaf ⟨41,(18830801337101922535,36472996377170786403),[f x5,g x6,f x8,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf132_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 132 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w132_256 132 256 (by decide +kernel)

private def w196_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (196,2048) 11 false
  let g := ticket (196,2048) 11 true
  .leaf ⟨44,(848952406853611556255,8862938119652501095929),[f x5,g x130],[]⟩
theorem leaf196_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 196 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w196_2048 196 2048 (by decide +kernel)

private def w260_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (260,2048) 11 false
  .leaf ⟨44,(41700711966398230204,328256967394537077627),[f x5,f x6,f x34,f x33],[]⟩
theorem leaf260_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 260 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w260_2048 260 2048 (by decide +kernel)

private def w324_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (324,512) 9 false
  let g := ticket (324,512) 9 true
  .leaf ⟨42,(69278322929970018506,109418989131512359209),[f x5,g x6,g x36,f x1,g x2,g x3,g x4],[]⟩
theorem leaf324_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 324 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w324_512 324 512 (by decide +kernel)

private def w452_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (452,512) 9 false
  let g := ticket (452,512) 9 true
  .leaf ⟨42,(289899210638544324925,328256967394537077627),[f x5,g x6,f x8,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf452_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 452 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w452_512 452 512 (by decide +kernel)

private def w516_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (516,1024) 10 false
  let g := ticket (516,1024) 10 true
  .leaf ⟨43,(496396997344292189444,984770902183611232881),[g x0,g x74,f x75,g x12,g x18,f x37,f x9,f x76,g x77,f x78],[]⟩
theorem leaf516_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 516 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w516_1024 516 1024 (by decide +kernel)

private def w580_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (580,2048) 11 false
  let g := ticket (580,2048) 11 true
  .leaf ⟨44,(92990863121794648583,328256967394537077627),[f x98,g x91,f x1,g x2,g x3,g x4],[]⟩
theorem leaf580_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 580 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w580_2048 580 2048 (by decide +kernel)

private def w708_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (708,2048) 11 false
  let g := ticket (708,2048) 11 true
  .leaf ⟨44,(340520770751859647804,984770902183611232881),[f x5,g x6],[]⟩
theorem leaf708_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 708 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w708_2048 708 2048 (by decide +kernel)

private def w772_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (772,2048) 11 false
  let g := ticket (772,2048) 11 true
  .leaf ⟨44,(123764953815032499611,328256967394537077627),[g x0,g x74,f x75,g x12,g x18,f x37,f x9,f x13,g x33],[]⟩
theorem leaf772_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 772 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w772_2048 772 2048 (by decide +kernel)

private def w1028_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1028,2048) 11 false
  .leaf ⟨44,(164797074739349634314,328256967394537077627),[f x5],[]⟩
theorem leaf1028_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1028 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1028_2048 1028 2048 (by decide +kernel)

private def w1092_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1092,2048) 11 false
  let g := ticket (1092,2048) 11 true
  .leaf ⟨44,(1575495944733860261909,2954312706550833698643),[f x5,g x6,f x8,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf1092_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1092 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1092_2048 1092 2048 (by decide +kernel)

private def w1220_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1220,4096) 12 false
  let g := ticket (1220,4096) 12 true
  .leaf ⟨45,(2640210733339931052110,8862938119652501095929),[g x0,f x16,g x129,f x139],[]⟩
theorem leaf1220_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1220 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1220_4096 1220 4096 (by decide +kernel)

private def w1284_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1284,4096) 12 false
  let g := ticket (1284,4096) 12 true
  .leaf ⟨45,(926231380486500460580,2954312706550833698643),[f x5,g x178,g x179,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf1284_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1284 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1284_4096 1284 4096 (by decide +kernel)

private def w1604_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1604,2048) 11 false
  let g := ticket (1604,2048) 11 true
  .leaf ⟨44,(771358040457189562190,984770902183611232881),[f x98,f x129,g x16,g x33],[]⟩
theorem leaf1604_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1604 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1604_2048 1604 2048 (by decide +kernel)

private def w1732_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1732,2048) 11 false
  let g := ticket (1732,2048) 11 true
  .leaf ⟨44,(2498718665530995792734,2954312706550833698643),[f x1,g x2,g x3,g x4],[]⟩
theorem leaf1732_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1732 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1732_2048 1732 2048 (by decide +kernel)

private def w1796_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1796,2048) 11 false
  let g := ticket (1796,2048) 11 true
  .leaf ⟨44,(95964479170767012808,109418989131512359209),[f x5,f x6,g x35,f x1,g x2,g x3,g x4],[]⟩
theorem leaf1796_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1796 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1796_2048 1796 2048 (by decide +kernel)

private def w3268_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3268,4096) 12 false
  let g := ticket (3268,4096) 12 true
  .leaf ⟨45,(2357226597722060533358,2954312706550833698643),[f x5,g x6],[]⟩
theorem leaf3268_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3268 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3268_4096 3268 4096 (by decide +kernel)

private def w3332_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3332,4096) 12 false
  .leaf ⟨45,(801129244587305769967,984770902183611232881),[f x5,f x6,f x8,f x108],[]⟩
theorem leaf3332_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3332 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3332_4096 3332 4096 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4 64 :=
  halves 4 64 (halves 4 128 (halves 4 256 (halves 4 512 (halves 4 1024 (leaf4_2048 iv bk) (leaf1028_2048 iv bk)) (leaf516_1024 iv bk)) (halves 260 512 (halves 260 1024 (leaf260_2048 iv bk) (halves 1284 2048 (leaf1284_4096 iv bk) (leaf3332_4096 iv bk))) (halves 772 1024 (leaf772_2048 iv bk) (leaf1796_2048 iv bk)))) (leaf132_256 iv bk)) (halves 68 128 (halves 68 256 (halves 68 512 (halves 68 1024 (leaf68_2048 iv bk) (leaf1092_2048 iv bk)) (halves 580 1024 (leaf580_2048 iv bk) (leaf1604_2048 iv bk))) (leaf324_512 iv bk)) (halves 196 256 (halves 196 512 (halves 196 1024 (leaf196_2048 iv bk) (halves 1220 2048 (leaf1220_4096 iv bk) (leaf3268_4096 iv bk))) (halves 708 1024 (leaf708_2048 iv bk) (leaf1732_2048 iv bk))) (leaf452_512 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid010
