import Collatz.Community.Ledger.OriginalRoot1958Node
import Collatz.Community.Ledger.OriginalHalfGateAudit
import Collatz.Community.Ledger.OriginalOwnerSmallPin
import Collatz.Community.Ledger.OriginalOwnerPhysicalCorner
import Collatz.Community.Ledger.OriginalPhysicalNarrowSteps
namespace CollatzConjecture.OriginalLastHalfOwner
open OriginalOwnerPhysicalCorner (Least)
open OriginalSmallTariffAnchor (point)
open OriginalRoot1958Contacts (owner buyer)
open OriginalMarkedOwner (Mark tariff)
open Row314CommonRank (parent Guard Paid)
open Row314CostedPointed (cap)
open ThreeHeightSixGateCertificates (value)
open private share from Collatz.Community.Ledger.OriginalOwnerPhysicalCorner

theorem necessary {extra : ℕ→Prop} {a b : ℕ} (least : Least a) (mark : Mark extra b)
    (large : cap*point<b) (failed : ¬ReachesOne b ∨ ¬ReachesOne (9*b-1))
    (row : b%9216=8146) (gap : 2*b<a) :
    ∃ h u, Guard h ∧ ¬Paid tariff h ∧ parent h=value owner u ∧ b=value buyer u ∧
      (∃ z,Row314CompFiveLocate.pick (h/8)=some z ∧ z.index=1958 ∧ z.parameter=u) ∧
      tariff (parent h)≤tariff b := by
  have pos : 0<b :=by omega
  have upperBad : ¬ReachesOne (9*b-1) :=failed.resolve_left (not_not_intro (least.2.2 b pos (by omega)))
  have hard : ¬OriginalHalfGateFloor.Tiny b := by
    rintro ⟨good,price⟩
    exact upperBad ((share (y:=shortcutStep^[11] (9*b-1)) ⟨11,0,rfl⟩).mpr (least.2.2 _ good (by omega)))
  obtain ⟨h,guard,unpaid,five,⟨z,picked,used,_⟩,_,bad⟩:=OriginalOwnerSmallPin.owner mark large
  obtain ⟨w,hit,head,form,_⟩:=Row314CompFiveLocate.pick_spec (h/8)
  obtain rfl : z=w :=Option.some.inj (picked.symm.trans hit)
  have exact : value z.claim.form z.parameter=parent h :=by rw [form];unfold parent;omega
  have bound:=OriginalHalfGateGraph.terminal OriginalHalfSegments.audit used row hard z.claim head
  rw [exact] at bound
  have id : z.index=1958 :=by
    by_contra off
    have more:=OriginalHalfGateFloor.room off
    have p : 0<parent h :=by unfold parent;omega
    have large':=Nat.mul_lt_mul_of_pos_right more p
    have small : parent h<b :=by omega
    have shape : parent h=2098+2304*(h/8) :=by unfold parent;omega
    obtain ⟨p1,s1,p2,s2⟩:=OriginalPhysicalNarrowSteps.companion _ _ shape
    rcases bad with l|r
    · exact l ((share (y:=shortcutStep^[7] (parent h)) ⟨7,0,rfl⟩).mpr (least.2.2 _ p1 (by omega)))
    · exact r ((share (y:=shortcutStep^[7] (9*parent h-1)) ⟨7,0,rfl⟩).mpr (least.2.2 _ p2 (by omega)))
  rw [id] at head used
  have eq:=Option.some.inj (head.symm.trans OriginalRoot1958Node.claim)
  have ownerEq : parent h=value owner z.parameter :=by rw [←exact,eq]
  have buyEq:=OriginalRoot1958Node.identifies used row
  have noPay:=unpaid.2.2.2.1
  refine ⟨h,z.parameter,guard,noPay,ownerEq,buyEq,⟨z,picked,id,rfl⟩,?_⟩
  by_contra! cheap
  have contacts:=OriginalRoot1958Contacts.labels z.parameter (by rw [←buyEq];omega) least.2.2
  rw [←buyEq,←ownerEq] at contacts
  exact noPay (.inr (.inr (.inl ⟨b,pos,by omega,cheap,contacts.1,contacts.2⟩)))
#print axioms necessary
end CollatzConjecture.OriginalLastHalfOwner
