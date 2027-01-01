import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid019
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

private def w206_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (206,4096) 12 false
  let g := ticket (206,4096) 12 true
  .leaf ⟨45,(446114235945488642129,8862938119652501095929),[f x5,g x6,f x81,f x82,g x35,f x1,g x2,g x3,g x4],[]⟩
theorem leaf206_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 206 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w206_4096 206 4096 (by decide +kernel)

private def w718_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (718,2048) 11 false
  let g := ticket (718,2048) 11 true
  .leaf ⟨44,(1035987667268034186080,2954312706550833698643),[f x5,g x6,f x19,f x38,f x39,f x81,f x82,g x35,f x1,g x2,g x3,g x4],[]⟩
theorem leaf718_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 718 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w718_2048 718 2048 (by decide +kernel)

private def w1230_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1230,2048) 11 false
  let g := ticket (1230,2048) 11 true
  .leaf ⟨44,(5323697531717227832222,8862938119652501095929),[f x5,f x23,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf1230_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1230 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1230_2048 1230 2048 (by decide +kernel)

private def w1742_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1742,2048) 11 false
  let g := ticket (1742,2048) 11 true
  .leaf ⟨44,(837714673514483678467,984770902183611232881),[f x5,g x6,f x81,f x82,g x35,f x1,g x2,g x3,g x4],[]⟩
theorem leaf1742_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1742 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1742_2048 1742 2048 (by decide +kernel)

private def w2254_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2254,4096) 12 false
  let g := ticket (2254,4096) 12 true
  .leaf ⟨45,(1625861098590579730031,2954312706550833698643),[f x5,g x6,f x19,f x38,f x39,f x81,f x82,g x35,f x1,g x2,g x3,g x4],[]⟩
theorem leaf2254_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2254 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2254_4096 2254 4096 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 206 512 :=
  halves 206 512 (halves 206 1024 (halves 206 2048 (leaf206_4096 iv bk) (leaf2254_4096 iv bk)) (leaf1230_2048 iv bk)) (halves 718 1024 (leaf718_2048 iv bk) (leaf1742_2048 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid019
