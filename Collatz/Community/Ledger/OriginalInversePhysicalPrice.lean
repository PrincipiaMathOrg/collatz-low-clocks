import Collatz.Community.Ledger.OriginalOwnerPhysicalCorner
import Collatz.Community.Ledger.OriginalNativeOwnerAlternatives
import Collatz.Community.Ledger.OriginalOwnerSmallPin
namespace CollatzConjecture.OriginalInversePhysicalPrice
open OriginalOwnerPhysicalCorner (Least Selection)
open OriginalInverseOwnerClock (Peak Short)
open OriginalMarkedOwner (Mark)
open OriginalSmallTariffAnchor (point)
open Row314CostedPointed (cap)
open ThreeHeightSixGateCertificates (value)
open Row314CommonRank (parent)
open OriginalPhysicalComponents (rep)

private theorem label (x j : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep^[j] x) := by
  rw [←OriginalPhysicalComponents.basin,←OriginalPhysicalComponents.basin,
    OriginalPhysicalComponents.rep_iff.mpr (show OriginalPhysicalComponents.Joined x (shortcutStep^[j] x) from ⟨j,0,rfl⟩)]
private theorem floor {a n : ℕ} (least : Least a) (pos : 0<n) (bad : ¬ReachesOne n) : a≤n :=
  le_of_not_gt (fun e=>bad (least.2.2 n pos e))

def Pair (a b : ℕ) := a≤2*b ∨ (b%9216=8146 ∧ 1024*a≤2187*b+250)

theorem split_price (selected : Selection) {extra : ℕ→Prop} {a b : ℕ} (least : Least a) (mark : Mark extra b)
    (large : cap*point<b) (fail : ¬ReachesOne b ∨ ¬ReachesOne (9*b-1)) : Pair a b := by
  classical
  have pos : 0<b := by omega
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
  obtain ⟨h,guard,unpaid,five,⟨z,picked,used,_⟩,owner_large,bad⟩:=OriginalOwnerSmallPin.owner mark large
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
theorem marked (selected : Selection) {extra : ℕ→Prop} {a b : ℕ} (least : Least a) (mark : Mark extra b)
    (large : cap*point<b) (fail : ¬ReachesOne b ∨ ¬ReachesOne (9*b-1)) : Peak b a := by
  have result:=split_price selected least mark large fail
  unfold Pair at result
  unfold Peak
  omega
#print axioms split_price
#print axioms marked
end CollatzConjecture.OriginalInversePhysicalPrice
