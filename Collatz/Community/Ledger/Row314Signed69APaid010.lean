import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid010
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

private def w16_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (16,512) 9 false
  let g := ticket (16,512) 9 true
  .leaf ⟨37,(42520476255441122,1350851717672992089),[g x48,f x49,g x50,f x60,g x59,g x58,f x122,g x123,g x124,g x125,f x126,g x127,g x191,f x87,f x304,f x192,g x193,g x57],[]⟩
theorem leaf16_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 16 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w16_512 16 512 (by decide +kernel)

private def w272_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (272,1024) 10 false
  let g := ticket (272,1024) 10 true
  .leaf ⟨38,(1076919502637905750,4052555153018976267),[g x48,f x49,g x50,f x60,g x59,g x58,f x122,g x123,g x124,g x125,f x126,g x127,g x57,g x114,g x630,g x70,g x28],[]⟩
theorem leaf272_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 272 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w272_1024 272 1024 (by decide +kernel)

private def w784_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (784,1024) 10 false
  let g := ticket (784,1024) 10 true
  .leaf ⟨38,(9309591237442181651,12157665459056928801),[g x48,f x49,g x50,f x60,g x59,g x58,f x122,g x123,g x124,g x125,f x126,g x127,f x30,g x31,f x32,f x33,g x34,f x37,g x36,f x419,g x55,f x24,g x23,g x22,g x21,g x145,g x852,g x131,g x57,g x114,g x630,g x70,g x28],[]⟩
theorem leaf784_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 784 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w784_1024 784 1024 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 16 256 :=
  halves 16 256 (leaf16_512 iv bk) (halves 272 512 (leaf272_1024 iv bk) (leaf784_1024 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid010
