import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid008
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

private def w1504_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1504,4096) 12 false
  let g := ticket (1504,4096) 12 true
  .leaf ⟨40,(4464487440835396181,12157665459056928801),[g x48,f x49,g x50,f x51,g x52,f x53,f x368,f x369,f x370,g x118,f x870,f x871,f x1504,g x1505,g x1506,f x1507,g x708,g x707,g x1508,f x1509,f x1314,g x1313,f x650,g x131,g x25,f x110,f x630,f x114,f x57,f x6,f x97,g x959,f x1372,g x696,g x697,g x698,g x121],[]⟩
theorem leaf1504_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1504 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1504_4096 1504 4096 (by decide +kernel)

private def w3552_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3552,8192) 13 false
  let g := ticket (3552,8192) 13 true
  .leaf ⟨41,(5271660085181930291,12157665459056928801),[g x48,f x49,g x50,f x51,g x52,f x53,f x368,f x369,f x370,g x118,f x870,f x871,f x1504,g x1505,g x1506,f x1507,g x708,g x707,g x1508,f x1509,f x1314,g x1313,f x650,g x131,g x25,f x110,f x24,g x23,g x22,g x21,g x539,g x942,g x213,g x675,g x57,f x80,g x926,g x28],[]⟩
theorem leaf3552_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3552 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3552_8192 3552 8192 (by decide +kernel)

private def w7648_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7648,8192) 13 false
  let g := ticket (7648,8192) 13 true
  .leaf ⟨41,(3783497604903464897,4052555153018976267),[g x48,f x49,g x50,f x51,g x52,f x53,f x368,f x369,f x370,g x118,f x870,f x871,f x1504,g x1505,g x1506,f x1507,g x708,g x707,g x1508,f x1509,f x1314,g x1313,f x650,g x131,g x25,f x110,f x24,g x23,g x22,g x21,g x539,g x942,g x213,g x675,g x57],[]⟩
theorem leaf7648_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7648 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7648_8192 7648 8192 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1504 2048 :=
  halves 1504 2048 (leaf1504_4096 iv bk) (halves 3552 4096 (leaf3552_8192 iv bk) (leaf7648_8192 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid008
