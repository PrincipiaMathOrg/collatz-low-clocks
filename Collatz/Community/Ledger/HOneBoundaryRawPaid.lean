import Collatz.Community.Ledger.HOneBoundaryPayment
import Collatz.Community.Ledger.HOneBoundarySingle

namespace CollatzConjecture.HOneBoundaryRawPaid
open HOneBoundaryLabelGraph (B)
open HOneBoundarySingle (accepts)
open Row314CommonRank (parent)
open Row314PaidCrossed (PaidCrossed)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem paid {h z : ℕ} (addr : parent h=B z) (verified : accepts z=true) :
    PaidCrossed Row314CrossedFloorBatchCriterion.weight h := by
  obtain merged|⟨a,s,support,joins⟩:=HOneBoundarySingle.sound verified
  · exact Or.inl (Or.inl (by rwa [addr]))
  have cert : HOneBoundaryGraphBook.Valid z (a+s*z) :=support z
  obtain ⟨pos,unit,lt⟩:=HOneBoundaryPayment.wallet Extra cert
  have cheap : Row314CrossedFloorBatchCriterion.weight (a+s*z)<Row314CrossedFloorBatchCriterion.weight (parent h) :=by
    rwa [addr]
  rcases joins with ⟨left,right⟩|⟨left,right⟩
  · exact .inl (.inr (.inr (.inl ⟨_,pos,unit,cheap,by rwa [addr],by rwa [addr]⟩)))
  · exact .inr ⟨_,pos,unit,cheap,by rwa [addr],by rwa [addr]⟩
#print axioms paid
end CollatzConjecture.HOneBoundaryRawPaid
