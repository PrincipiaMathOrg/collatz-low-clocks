import Collatz.Community.Ledger.HeavyLockOriginalPrice
import Collatz.Community.Ledger.HeavyLockFloorBook
import Collatz.Community.Ledger.HeavyLockFloorTariff
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
namespace CollatzConjecture.HeavyLockPurchased
open HeavyLockFloorBook (Plate plates Hit B D)
open HeavyLockOriginalPrice (Mark cost)
open Row314CommonRank (parent)
set_option exponentiation.threshold 2048

theorem paid (extra : ℕ→Prop) {x : Plate} (mem : x∈plates) {h t : ℕ}
    (src : parent h=B t) (hit : Hit x t) : Row314PaidCrossed.PaidCrossed (cost extra) h := by
  obtain ⟨v,cheap,deep,lo,hi⟩:=HeavyLockFloorBook.receipt mem hit
  have physical : HeavyLockFloorTariff.stock ThreeRow224Closed.scale (D v)=D v := HeavyLockFloorTariff.unit _ v
  have price : cost extra (B t)=Row314CostedPointed.K*(2^30*B t) := HeavyLockOriginalPrice.price extra deep
  have pos : 0<D v := by unfold D;omega
  have one : D v%9=1 := by unfold D;omega
  have kpos : 0<Row314CostedPointed.K := Nat.succ_pos _
  have fits : cost extra (D v)<cost extra (parent h) := by
    classical
    rw [src,price]
    by_cases mark : Mark extra (D v)
    · rw [show cost extra (D v)=D v from Row314CostlyTerminalLift.at_discount mark]
      exact cheap.trans_le (Nat.le_mul_of_pos_left _ kpos)
    rw [show cost extra (D v)=Row314CostedPointed.K*HeavyLockFloorTariff.stock ThreeRow224Closed.scale (D v) from
      Row314CostlyTerminalLift.at_retained mark,physical]
    exact Nat.mul_lt_mul_of_pos_left cheap kpos
  cases flip : x.reverse with
  | false =>
    apply Or.inl
    apply Or.inr;apply Or.inr;apply Or.inl
    refine ⟨D v,pos,one,fits,⟨x.l,x.p,?_⟩,⟨x.r,x.s,?_⟩⟩
    · rw [src];simpa [flip,HeavyLockFloorBook.limb] using lo
    · rw [src];simpa [flip,HeavyLockFloorBook.limb] using hi
  | true =>
    apply Or.inr
    refine ⟨D v,pos,one,fits,⟨x.l,x.p,?_⟩,⟨x.r,x.s,?_⟩⟩
    · rw [src];simpa [flip,HeavyLockFloorBook.limb] using lo
    · rw [src];simpa [flip,HeavyLockFloorBook.limb] using hi

theorem original {x : Plate} (mem : x∈plates) {h t : ℕ} (src : parent h=B t) (hit : Hit x t) :
    Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h :=
  paid _ mem src hit

#print axioms paid
#print axioms original
end CollatzConjecture.HeavyLockPurchased
