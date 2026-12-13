import Collatz.Community.Ledger.OriginalLastHalfOwner
import Collatz.Community.Ledger.OriginalAllH2Owners
import Collatz.Community.Ledger.OriginalInversePhysicalPrice
import Collatz.Community.Ledger.OriginalOwnerPhysicalCorner
import Collatz.Community.Ledger.OriginalNativeOwnerAlternatives
import Collatz.Community.Ledger.OriginalOwnerSmallPin
namespace CollatzConjecture.OriginalAllPhysicalGate
open OriginalOwnerPhysicalCorner (Least Selection)
open OriginalInverseOwnerClock (Peak Short)
open OriginalMarkedOwner (Mark)
open OriginalSmallTariffAnchor (point)
open Row314CostedPointed (cap)
open ThreeHeightSixGateCertificates (value)
open Row314CommonRank (parent)
open OriginalPhysicalComponents (rep)

open OriginalInversePhysicalPrice (Pair)
open private label floor from Collatz.Community.Ledger.OriginalInversePhysicalPrice
theorem split_price (selected : Selection) {extra : ℕ→Prop} {a b : ℕ} (least : Least a) (mark : Mark extra b)
    (fail : ¬ReachesOne b ∨ ¬ReachesOne (9*b-1)) : Pair a b := by
  classical
  have pos : 0<b :=by have row:=mark.1.1;omega
  by_cases short : Short b
  · rcases fail with l|r
    · have small:=floor least pos l
      unfold Pair;omega
    · obtain ⟨y,good,limit,j,k,agree⟩:=OriginalInverseOwnerClock.dichotomy mark.1.1 short
      have caps (win : ReachesOne y) : ReachesOne (9*b-1) := (label _ j).mpr (by rw [agree];exact (label y k).mp win)
      have small:=floor least good (fun win=>r (caps win))
      unfold Pair
      rcases limit with easy|⟨hard,price⟩
      · exact .inl (small.trans easy)
      · exact .inr ⟨hard,by omega⟩
  obtain ⟨h,guard,unpaid,five,⟨z,picked,used,_⟩,owner_large,bad⟩:=OriginalAllH2Owners.owner mark
  obtain ⟨w,hit,head,form,_⟩:=Row314CompFiveLocate.pick_spec (h/8)
  obtain rfl : z=w :=Option.some.inj (picked.symm.trans hit)
  have exact : value z.claim.form z.parameter=parent h := by rw [form];unfold parent;omega
  have graph:=OriginalNativeOwnerAlternatives.terminal OriginalOwnerSegments.audit used mark.1.1 short z.claim head
  rw [exact] at graph
  have rich:=OriginalNativeOwnerTable.room (selected _ _ picked)
  have p : 0<parent h :=by unfold parent;omega
  have smaller : parent h<b := by
    by_contra! cmp
    have one:=Nat.mul_lt_mul_of_pos_right rich p
    have two:=Nat.mul_le_mul_left 64 cmp
    omega
  have shape : parent h=2098+2304*(h/8) := by unfold parent;omega
  obtain ⟨lo,lower,hi,upper⟩:=OriginalPhysicalNarrowSteps.companion _ _ shape
  rcases bad with l|r
  · have small:=floor least lo (fun win=>l ((label _ 7).mpr win))
    unfold Pair;omega
  · have small:=floor least hi (fun win=>r ((label _ 7).mpr win))
    unfold Pair;omega

end CollatzConjecture.OriginalAllPhysicalGate
namespace CollatzConjecture.OriginalAllPhysicalGate
open OriginalOwnerPhysicalCorner (Least)
open OriginalSmallTariffAnchor (point)
open OriginalRoot1958Contacts (owner buyer)
open OriginalMarkedOwner (Mark tariff)
open Row314CommonRank (parent Guard Paid)
open Row314CostedPointed (cap)
open ThreeHeightSixGateCertificates (value)
open private share from Collatz.Community.Ledger.OriginalOwnerPhysicalCorner

theorem necessary {extra : ℕ→Prop} {a b : ℕ} (least : Least a) (mark : Mark extra b)
    (failed : ¬ReachesOne b ∨ ¬ReachesOne (9*b-1))
    (row : b%9216=8146) (gap : 2*b<a) :
    ∃ h u, Guard h ∧ ¬Paid tariff h ∧ parent h=value owner u ∧ b=value buyer u ∧
      (∃ z,Row314CompFiveLocate.pick (h/8)=some z ∧ z.index=1958 ∧ z.parameter=u) ∧
      tariff (parent h)≤tariff b := by
  have pos : 0<b :=by have rr:=mark.1.1;omega
  have upperBad : ¬ReachesOne (9*b-1) :=failed.resolve_left (not_not_intro (least.2.2 b pos (by omega)))
  have hard : ¬OriginalHalfGateFloor.Tiny b := by
    rintro ⟨good,price⟩
    exact upperBad ((share (y:=shortcutStep^[11] (9*b-1)) ⟨11,0,rfl⟩).mpr (least.2.2 _ good (by omega)))
  obtain ⟨h,guard,unpaid,five,⟨z,picked,used,_⟩,_,bad⟩:=OriginalAllH2Owners.owner mark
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
end CollatzConjecture.OriginalAllPhysicalGate
