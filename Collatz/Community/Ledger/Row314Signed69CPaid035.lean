import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid035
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

private def w21_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (21,1024) 10 false
  let g := ticket (21,1024) 10 true
  .leaf ⟨43,(4947548509784411070236,239299329230617529590083),[g x0,g x37,g x45,g x44,g x43,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf21_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 21 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w21_1024 21 1024 (by decide +kernel)

private def w277_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (277,2048) 11 false
  let g := ticket (277,2048) 11 true
  .leaf ⟨44,(32386190408719396733879,239299329230617529590083),[g x0,f x9,f x10,g x30,f x1,g x2,g x3,g x4],[]⟩
theorem leaf277_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 277 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w277_2048 277 2048 (by decide +kernel)

private def w533_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (533,1024) 10 false
  let g := ticket (533,1024) 10 true
  .leaf ⟨43,(41532404375031058621759,79766443076872509863361),[g x0,f x9,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf533_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 533 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w533_1024 533 1024 (by decide +kernel)

private def w789_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (789,2048) 11 false
  let g := ticket (789,2048) 11 true
  .leaf ⟨44,(30737007572124593043800,79766443076872509863361),[g x0,g x37,g x45,g x44,g x43,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf789_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 789 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w789_2048 789 2048 (by decide +kernel)

private def w1301_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1301,2048) 11 false
  let g := ticket (1301,2048) 11 true
  .leaf ⟨44,(50678618341342720509640,79766443076872509863361),[g x0,f x1,g x2,g x3,g x4],[]⟩
theorem leaf1301_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1301 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1301_2048 1301 2048 (by decide +kernel)

private def w1813_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1813,2048) 11 false
  let g := ticket (1813,2048) 11 true
  .leaf ⟨44,(23540076370186949325160,26588814358957503287787),[g x0,f x9,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf1813_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1813 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1813_2048 1813 2048 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 21 256 :=
  halves 21 256 (halves 21 512 (leaf21_1024 iv bk) (leaf533_1024 iv bk)) (halves 277 512 (halves 277 1024 (leaf277_2048 iv bk) (leaf1301_2048 iv bk)) (halves 789 1024 (leaf789_2048 iv bk) (leaf1813_2048 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid035
