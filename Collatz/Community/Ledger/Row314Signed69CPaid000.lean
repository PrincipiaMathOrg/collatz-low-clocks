import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid000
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

private def w0_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (0,256) 8 false
  let g := ticket (0,256) 8 true
  .leaf ⟨41,(24412580123235796,36472996377170786403),[g x0,f x9,f x13,g x14,g x15,f x1,g x2,g x3,g x4],[]⟩
theorem leaf0_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 0 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w0_256 0 256 (by decide +kernel)

private def w64_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (64,2048) 11 false
  let g := ticket (64,2048) 11 true
  .leaf ⟨44,(30856483151153771840,984770902183611232881),[g x0,f x9,f x13,g x14,g x15,f x1,g x2,g x3,g x4],[]⟩
theorem leaf64_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 64 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w64_2048 64 2048 (by decide +kernel)

private def w128_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (128,256) 8 false
  let g := ticket (128,256) 8 true
  .leaf ⟨41,(54782732306125886993,109418989131512359209),[g x0,f x9,f x13,g x14,g x15,f x16,f x17,g x12,g x18,g x19],[]⟩
theorem leaf128_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 128 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w128_256 128 256 (by decide +kernel)

private def w192_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (192,512) 9 false
  let g := ticket (192,512) 9 true
  .leaf ⟨42,(123206219383505965193,328256967394537077627),[g x0,f x9,f x13,g x14,g x15,f x1,g x2,g x3,g x4],[]⟩
theorem leaf192_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 192 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w192_512 192 512 (by decide +kernel)

private def w320_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (320,1024) 10 false
  let g := ticket (320,1024) 10 true
  .leaf ⟨43,(923717075544631055699,2954312706550833698643),[g x0,f x9,f x13,g x14,g x15,f x1,g x2,g x3,g x4],[]⟩
theorem leaf320_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 320 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w320_1024 320 1024 (by decide +kernel)

private def w448_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (448,1024) 10 false
  let g := ticket (448,1024) 10 true
  .leaf ⟨43,(47889117180129084001,109418989131512359209),[f x5,f x23,g x60],[]⟩
theorem leaf448_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 448 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w448_1024 448 1024 (by decide +kernel)

private def w576_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (576,1024) 10 false
  let g := ticket (576,1024) 10 true
  .leaf ⟨43,(554098417394113160120,984770902183611232881),[g x0,f x9,f x13,g x14,g x15,f x16,f x17,g x12,g x18,g x19],[]⟩
theorem leaf576_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 576 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w576_1024 576 1024 (by decide +kernel)

private def w832_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (832,1024) 10 false
  let g := ticket (832,1024) 10 true
  .leaf ⟨43,(800291142940015968340,984770902183611232881),[g x0,f x9,f x13,g x14,g x15,f x16,f x17,g x12,f x58,g x59,f x1,g x2,g x3,g x4],[]⟩
theorem leaf832_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 832 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w832_1024 832 1024 (by decide +kernel)

private def w960_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (960,1024) 10 false
  let g := ticket (960,1024) 10 true
  .leaf ⟨43,(307795835237655790817,328256967394537077627),[f x5,f x23,g x4],[]⟩
theorem leaf960_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 960 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w960_1024 960 1024 (by decide +kernel)

private def w1088_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1088,2048) 11 false
  let g := ticket (1088,2048) 11 true
  .leaf ⟨44,(174413978080986462760,328256967394537077627),[f x5,g x6,f x99,g x100],[]⟩
theorem leaf1088_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1088 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1088_2048 1088 2048 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 0 64 :=
  halves 0 64 (halves 0 128 (leaf0_256 iv bk) (leaf128_256 iv bk)) (halves 64 128 (halves 64 256 (halves 64 512 (halves 64 1024 (leaf64_2048 iv bk) (leaf1088_2048 iv bk)) (leaf576_1024 iv bk)) (halves 320 512 (leaf320_1024 iv bk) (leaf832_1024 iv bk))) (halves 192 256 (leaf192_512 iv bk) (halves 448 512 (leaf448_1024 iv bk) (leaf960_1024 iv bk))))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid000
