import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid102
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

private def w19_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (19,1024) 10 false
  let g := ticket (19,1024) 10 true
  .leaf ⟨38,(8405937173113552,450283905890997363),[f x3,f x4,f x92,f x5,f x492,g x228,g x227,f x18,f x101,g x102,f x120,g x121],[]⟩
theorem leaf19_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 19 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w19_1024 19 1024 (by decide +kernel)

private def w275_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (275,1024) 10 false
  let g := ticket (275,1024) 10 true
  .leaf ⟨38,(120976913645862893,450283905890997363),[f x3,f x4,f x92,f x265,f x264,g x224,g x497,g x498,g x57,g x515,f x142],[]⟩
theorem leaf275_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 275 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w275_1024 275 1024 (by decide +kernel)

private def w531_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (531,1024) 10 false
  let g := ticket (531,1024) 10 true
  .leaf ⟨38,(700643670355836701,1350851717672992089),[f x3,f x4,f x92,f x5,f x492,g x228,g x227,f x197,f x7,g x8],[]⟩
theorem leaf531_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 531 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w531_1024 531 1024 (by decide +kernel)

private def w787_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (787,1024) 10 false
  let g := ticket (787,1024) 10 true
  .leaf ⟨38,(115372955530453858,150094635296999121),[f x3,f x4,f x92,g x118,f x492,g x228,g x227,f x6,f x97,g x114,f x149,f x150,g x28],[]⟩
theorem leaf787_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 787 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w787_1024 787 1024 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 19 256 :=
  halves 19 256 (halves 19 512 (leaf19_1024 iv bk) (leaf531_1024 iv bk)) (halves 275 512 (leaf275_1024 iv bk) (leaf787_1024 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid102
