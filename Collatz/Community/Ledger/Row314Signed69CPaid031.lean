import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid031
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

private def w1006_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1006,4096) 12 false
  let g := ticket (1006,4096) 12 true
  .leaf ⟨45,(2177156837440117762427,8862938119652501095929),[f x5,g x24,g x3,g x4],[]⟩
theorem leaf1006_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1006 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1006_4096 1006 4096 (by decide +kernel)

private def w2030_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2030,4096) 12 false
  let g := ticket (2030,4096) 12 true
  .leaf ⟨45,(4392891367353243036409,8862938119652501095929),[f x1,g x2,g x3,g x4],[]⟩
theorem leaf2030_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2030 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2030_4096 2030 4096 (by decide +kernel)

private def w3054_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3054,4096) 12 false
  let g := ticket (3054,4096) 12 true
  .leaf ⟨45,(2202875299088789436797,2954312706550833698643),[f x5,g x3,g x4],[]⟩
theorem leaf3054_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3054 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3054_4096 3054 4096 (by decide +kernel)

private def w4078_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4078,4096) 12 false
  let g := ticket (4078,4096) 12 true
  .leaf ⟨45,(26473081281538480753121,26588814358957503287787),[f x28,g x184],[]⟩
theorem leaf4078_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4078 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4078_4096 4078 4096 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1006 1024 :=
  halves 1006 1024 (halves 1006 2048 (leaf1006_4096 iv bk) (leaf3054_4096 iv bk)) (halves 2030 2048 (leaf2030_4096 iv bk) (leaf4078_4096 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid031
