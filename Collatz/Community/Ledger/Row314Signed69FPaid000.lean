import Collatz.Community.Ledger.Row314Signed69FOffers

namespace CollatzConjecture.Row314Signed69FPaid000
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
open Row314Signed69FPaidCore
open Row314Signed69FOffers

private def w0_1 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (0,1) 0 false
  .leaf ⟨37,(226066889298273047,4052555153018976267),[f x0],[]⟩
theorem leaf0_1 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 0 1 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w0_1 0 1 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 0 1 :=
  leaf0_1 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed69FPaid000
