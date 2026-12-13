import Collatz.Community.Ledger.TernaryReversal30Book
import Collatz.Community.Ledger.MersenneAdjacentPrice
import Collatz.Community.Ledger.ScaledOuterWallet
import Collatz.Community.Ledger.TernaryReversal33Book
namespace CollatzConjecture.TernaryReversal33Price
open TriplingNineStackedThree EvenCoverActualParent PositiveReversalCells
def covers (b : ℕ) := TernaryReversal30Book.covers b || TernaryReversal33Book.covers b

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (b : ℕ)
    (bot : Bottom b) (below : TriplingAgreementBelowWith W P b) (hit : covers b=true) :
    P b ↔ P (9*b-1) := by
  have witness : ∃ w : Cell, good w=true ∧ b % w.parent.2=w.parent.1 := by
    rcases Bool.or_eq_true_iff.mp hit with old|extra
    · obtain ⟨w,mem,phase⟩:=List.any_eq_true.mp old
      exact ⟨w,List.all_eq_true.mp TernaryReversal30Book.checked w mem,beq_iff_eq.mp phase⟩
    obtain ⟨w,mem,phase⟩:=List.any_eq_true.mp extra
    exact ⟨w,List.all_eq_true.mp TernaryReversal33Book.checked w mem,beq_iff_eq.mp phase⟩
  obtain ⟨w,valid,phase⟩:=witness
  have addr:=decompose phase
  rw [←addr]
  apply discharge valid _ inv
  intro c pos row unit cash
  apply below _ pos unit
  rw [MersenneAdjacentPrice.exact_fee row]
  rw [addr] at cash
  exact cash.trans_le (ScaledOuterWallet.floor bot)
#print axioms pay
end CollatzConjecture.TernaryReversal33Price
