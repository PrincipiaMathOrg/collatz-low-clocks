import Collatz.Community.Ledger.Row314Signed613PaidCore

namespace CollatzConjecture.Row314Signed613Paid000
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
open Row314Signed613PaidCore

private def w0_1 : Row314RegisteredPathCover.Tree Slot := .leaf ⟨37,(273337361154169156,1350851717672992089),[⟨.w775,(56954902124680,281474976710656),82,false⟩,⟨.w11175,(6789553,33554432),83,true⟩,⟨.w11174,(6789553,33554432),73,true⟩],[]⟩
theorem leaf0_1 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 0 1 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w0_1 0 1 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 0 1 :=
  leaf0_1 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed613Paid000
