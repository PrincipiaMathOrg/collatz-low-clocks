import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid023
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

private def w174_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (174,512) 9 false
  let g := ticket (174,512) 9 true
  .leaf ⟨42,(334997806120625313170,984770902183611232881),[f x5,g x6,g x34,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf174_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 174 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w174_512 174 512 (by decide +kernel)

private def w430_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (430,1024) 10 false
  let g := ticket (430,1024) 10 true
  .leaf ⟨43,(137897209535405154935,328256967394537077627),[f x5,g x6,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf430_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 430 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w430_1024 430 1024 (by decide +kernel)

private def w942_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (942,4096) 12 false
  .leaf ⟨45,(679557809773515810935,2954312706550833698643),[f x20],[]⟩
theorem leaf942_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 942 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w942_4096 942 4096 (by decide +kernel)

private def w1966_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1966,8192) 13 false
  let g := ticket (1966,8192) 13 true
  .leaf ⟨46,(6381611938850509060181,26588814358957503287787),[f x5,g x6,f x60,g x82],[]⟩
theorem leaf1966_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1966 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1966_8192 1966 8192 (by decide +kernel)

private def w2990_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2990,4096) 12 false
  let g := ticket (2990,4096) 12 true
  .leaf ⟨45,(718904721016310886752,984770902183611232881),[g x9,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf2990_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2990 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2990_4096 2990 4096 (by decide +kernel)

private def w4014_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4014,8192) 13 false
  .leaf ⟨46,(4342938509529961627376,8862938119652501095929),[f x20],[]⟩
theorem leaf4014_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4014 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4014_8192 4014 8192 (by decide +kernel)

private def w6062_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6062,16384) 14 false
  let g := ticket (6062,16384) 14 true
  .leaf ⟨47,(3279336519721543450679,8862938119652501095929),[f x5,g x6,f x19,f x26,f x235,f x276,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf6062_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6062 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6062_16384 6062 16384 (by decide +kernel)

private def w8110_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (8110,8192) 13 false
  let g := ticket (8110,8192) 13 true
  .leaf ⟨46,(2924802523118737391780,2954312706550833698643),[g x9,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf8110_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 8110 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w8110_8192 8110 8192 (by decide +kernel)

private def w14254_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (14254,16384) 14 false
  let g := ticket (14254,16384) 14 true
  .leaf ⟨47,(23132416738643381995931,26588814358957503287787),[g x9,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf14254_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 14254 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w14254_16384 14254 16384 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 174 256 :=
  halves 174 256 (leaf174_512 iv bk) (halves 430 512 (leaf430_1024 iv bk) (halves 942 1024 (halves 942 2048 (leaf942_4096 iv bk) (leaf2990_4096 iv bk)) (halves 1966 2048 (halves 1966 4096 (leaf1966_8192 iv bk) (halves 6062 8192 (leaf6062_16384 iv bk) (leaf14254_16384 iv bk))) (halves 4014 4096 (leaf4014_8192 iv bk) (leaf8110_8192 iv bk)))))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid023
