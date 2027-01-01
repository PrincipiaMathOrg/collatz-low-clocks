import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid040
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

private def w29_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (29,128) 7 false
  let g := ticket (29,128) 7 true
  .leaf ⟨40,(74810145617543050976,328256967394537077627),[f x5,g x6,g x10,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf29_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 29 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w29_128 29 128 (by decide +kernel)

private def w93_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (93,512) 9 false
  let g := ticket (93,512) 9 true
  .leaf ⟨42,(179203971986108692343,984770902183611232881),[g x10,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf93_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 93 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w93_512 93 512 (by decide +kernel)

private def w221_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (221,256) 8 false
  let g := ticket (221,256) 8 true
  .leaf ⟨41,(94532599451558111236,109418989131512359209),[f x11,g x12,f x1,g x2,g x3,g x4],[]⟩
theorem leaf221_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 221 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w221_256 221 256 (by decide +kernel)

private def w349_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (349,1024) 10 false
  let g := ticket (349,1024) 10 true
  .leaf ⟨43,(335794711538957154392,984770902183611232881),[g x0,f x9,g x25,g x10,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf349_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 349 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w349_1024 349 1024 (by decide +kernel)

private def w861_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (861,1024) 10 false
  let g := ticket (861,1024) 10 true
  .leaf ⟨43,(276060054210254256944,328256967394537077627),[f x5,g x6,f x8],[]⟩
theorem leaf861_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 861 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w861_1024 861 1024 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 29 64 :=
  halves 29 64 (leaf29_128 iv bk) (halves 93 128 (halves 93 256 (leaf93_512 iv bk) (halves 349 512 (leaf349_1024 iv bk) (leaf861_1024 iv bk))) (leaf221_256 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid040
