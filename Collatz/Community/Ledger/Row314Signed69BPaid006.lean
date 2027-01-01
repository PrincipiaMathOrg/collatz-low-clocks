import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid006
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

private def w24_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (24,512) 9 false
  let g := ticket (24,512) 9 true
  .leaf ⟨37,(576086413149934022,12157665459056928801),[f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,g x478,f x10,g x11],[]⟩
theorem leaf24_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 24 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w24_512 24 512 (by decide +kernel)

private def w56_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (56,128) 7 false
  let g := ticket (56,128) 7 true
  .leaf ⟨35,(593751335262663143,1350851717672992089),[f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,f x105,g x106,g x107,g x108],[]⟩
theorem leaf56_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 56 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w56_128 56 128 (by decide +kernel)

private def w88_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (88,512) 9 false
  let g := ticket (88,512) 9 true
  .leaf ⟨37,(698598198510683374,4052555153018976267),[f x50,g x169,g x95,g x94,g x373,f x311,f x641,f x642,f x571,g x570,g x495,f x643,g x48,f x203,g x204,g x446,f x447,g x232,f x89,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,g x478,g x11],[]⟩
theorem leaf88_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 88 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w88_512 88 512 (by decide +kernel)

private def w120_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (120,512) 9 false
  let g := ticket (120,512) 9 true
  .leaf ⟨37,(317294298524789797,1350851717672992089),[g x119,f x120,f x634,f x635,f x636,f x637,g x17,g x18,f x19,g x20,g x329,g x330,f x89,g x274,g x383,g x384,f x272,f x271,f x382,g x534,f x553,f x182,f x310,f x309,g x304,g x303,g x606,g x607,f x2,g x24,g x25],[]⟩
theorem leaf120_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 120 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w120_512 120 512 (by decide +kernel)

private def w152_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (152,1024) 10 false
  let g := ticket (152,1024) 10 true
  .leaf ⟨38,(1807751388957083111,12157665459056928801),[f x737,f x738,f x460,g x270,g x89,f x232,g x447,f x446,f x204,g x203,g x81,f x82,g x83,g x84,g x349,g x314,g x315,g x24,g x25],[]⟩
theorem leaf152_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 152 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w152_1024 152 1024 (by decide +kernel)

private def w216_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (216,256) 8 false
  let g := ticket (216,256) 8 true
  .leaf ⟨36,(1141157991176951627,1350851717672992089),[f x302,f x303,f x304,g x305,f x306,g x307,f x308,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25],[]⟩
theorem leaf216_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 216 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w216_256 216 256 (by decide +kernel)

private def w248_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (248,256) 8 false
  let g := ticket (248,256) 8 true
  .leaf ⟨36,(436671485295358546,450283905890997363),[f x50,f x75,f x76,f x77,f x89,f x140,g x5,g x6,g x7,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25],[]⟩
theorem leaf248_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 248 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w248_256 248 256 (by decide +kernel)

private def w280_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (280,512) 9 false
  let g := ticket (280,512) 9 true
  .leaf ⟨37,(2218306380892799474,4052555153018976267),[f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25],[]⟩
theorem leaf280_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 280 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w280_512 280 512 (by decide +kernel)

private def w344_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (344,512) 9 false
  let g := ticket (344,512) 9 true
  .leaf ⟨37,(8174627325060514523,12157665459056928801),[f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x25,f x54,f x471],[]⟩
theorem leaf344_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 344 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w344_512 344 512 (by decide +kernel)

private def w376_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (376,512) 9 false
  let g := ticket (376,512) 9 true
  .leaf ⟨37,(2978160472083857525,4052555153018976267),[f x151,g x135,g x17,g x18,f x19,g x20,g x329,g x330,f x89,g x274,g x383,g x384,f x272,f x271,g x147,f x406,f x310,f x309,g x304,g x303,g x606,g x607,f x2,g x24,g x25],[]⟩
theorem leaf376_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 376 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w376_512 376 512 (by decide +kernel)

private def w408_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (408,2048) 11 false
  let g := ticket (408,2048) 11 true
  .leaf ⟨39,(7270751630581972967,36472996377170786403),[f x737,f x738,f x460,g x270,g x89,f x232,g x447,f x446,f x204,g x203,g x81,f x82,g x83,g x84,g x349,g x314,g x315,g x24,g x25],[]⟩
theorem leaf408_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 408 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w408_2048 408 2048 (by decide +kernel)

private def w664_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (664,1024) 10 false
  let g := ticket (664,1024) 10 true
  .leaf ⟨38,(23659752355456642535,36472996377170786403),[f x737,f x738,f x460,g x270,g x89,f x232,g x447,f x446,f x204,g x203,g x81,f x82,g x83,g x84,g x349,g x314,g x315,g x24,g x25,g x478,g x11],[]⟩
theorem leaf664_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 664 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w664_1024 664 1024 (by decide +kernel)

private def w920_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (920,2048) 11 false
  let g := ticket (920,2048) 11 true
  .leaf ⟨39,(147501006523872026111,328256967394537077627),[f x737,f x738,f x460,g x270,g x89,f x232,g x447,f x446,f x204,g x203,g x81,f x82,g x83,g x84,g x349,g x314,g x315,f x51,f x53,f x471,g x935,g x478,g x11],[]⟩
theorem leaf920_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 920 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w920_2048 920 2048 (by decide +kernel)

private def w1432_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1432,2048) 11 false
  let g := ticket (1432,2048) 11 true
  .leaf ⟨39,(76521749457502098506,109418989131512359209),[f x737,f x738,f x460,g x270,g x89,f x232,g x447,f x446,f x204,g x203,g x81,f x82,g x83,g x84,g x349,g x314,g x315,g x24,g x25,g x478,g x11],[]⟩
theorem leaf1432_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1432 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1432_2048 1432 2048 (by decide +kernel)

private def w1944_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1944,2048) 11 false
  let g := ticket (1944,2048) 11 true
  .leaf ⟨39,(103876496740380188308,109418989131512359209),[f x737,f x738,f x460,g x270,g x89,f x232,g x447,f x446,f x204,g x203,g x81,f x82,g x83,g x84,g x349,g x314,g x315,g x655,f x953,f x202,f x201,g x391,f x390,f x389,f x954,g x955,g x212,f x213,g x214,f x211,g x478,g x11],[]⟩
theorem leaf1944_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1944 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1944_2048 1944 2048 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 24 32 :=
  halves 24 32 (halves 24 64 (halves 24 128 (halves 24 256 (leaf24_512 iv bk) (leaf280_512 iv bk)) (halves 152 256 (halves 152 512 (leaf152_1024 iv bk) (leaf664_1024 iv bk)) (halves 408 512 (halves 408 1024 (leaf408_2048 iv bk) (leaf1432_2048 iv bk)) (halves 920 1024 (leaf920_2048 iv bk) (leaf1944_2048 iv bk))))) (halves 88 128 (halves 88 256 (leaf88_512 iv bk) (leaf344_512 iv bk)) (leaf216_256 iv bk))) (halves 56 64 (leaf56_128 iv bk) (halves 120 128 (halves 120 256 (leaf120_512 iv bk) (leaf376_512 iv bk)) (leaf248_256 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid006
