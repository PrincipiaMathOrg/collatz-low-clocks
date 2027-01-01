import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid009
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

private def w36_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (36,128) 7 false
  let g := ticket (36,128) 7 true
  .leaf ⟨35,(42520083819584237,150094635296999121),[g x119,f x120,f x104,g x124,f x125,g x126,g x127,f x128,f x129,f x130,g x131,f x132,f x133,f x2,f x3,f x4,g x5,g x6,g x7,g x8,g x9],[]⟩
theorem leaf36_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 36 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w36_128 36 128 (by decide +kernel)

private def w100_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (100,256) 8 false
  let g := ticket (100,256) 8 true
  .leaf ⟨36,(58783700734041899,150094635296999121),[g x119,f x120,f x318,f x317,g x316,g x130,g x129,g x128,f x360,g x361,g x257,f x258,g x259,g x244,g x245,f x246,g x247,g x248,f x249,g x250,f x251,f x252,g x8,g x9],[]⟩
theorem leaf100_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 100 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w100_256 100 256 (by decide +kernel)

private def w228_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (228,256) 8 false
  let g := ticket (228,256) 8 true
  .leaf ⟨36,(44610339460847153,50031545098999707),[f x50,f x241,f x240,g x243,g x244,g x245,f x246,g x247,g x248,f x249,g x250,f x251,f x252,g x8,g x9],[]⟩
theorem leaf228_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 228 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w228_256 228 256 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 36 64 :=
  halves 36 64 (leaf36_128 iv bk) (halves 100 128 (leaf100_256 iv bk) (leaf228_256 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid009
