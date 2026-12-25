import Collatz.Community.Ledger.OriginalOwnerBudgetAudit
import Collatz.Community.Ledger.OriginalMarkedOwner
namespace CollatzConjecture.OriginalOwnerPhysicalCorner
open OriginalOwnerGateFloor (Dips)
open OriginalNativeOwnerTable (level exceptions)
open OriginalSmallOrdinaryDonor (pin)
open OriginalMarkedOwner (Mark)
open Row314CommonRank (parent)
open Row314CostedPointed (cap)
open OriginalPhysicalComponents (rep)
open ThreeHeightSixGateCertificates (value)

def Least (a : ℕ) := 0<a ∧ ¬ReachesOne a ∧ ∀ n,0<n → n<a → ReachesOne n
def Selection := ∀ t z,Row314CompFiveLocate.pick t=some z → z.index∉exceptions

private theorem share {x y : ℕ} (link : OriginalPhysicalComponents.Joined x y) : ReachesOne x ↔ ReachesOne y := by
  rw [←OriginalPhysicalComponents.basin,←OriginalPhysicalComponents.basin,OriginalPhysicalComponents.rep_iff.mpr link]
private theorem four {x : ℕ} (pos : 0<x) : ReachesOne (4*x-1) ↔ ReachesOne (9*x-1) := by
  apply share
  refine ⟨2,0,?_⟩
  change shortcutStep (shortcutStep (4*x-1))=9*x-1
  have a : shortcutStep (4*x-1)=6*x-1 := by unfold shortcutStep;split <;> simp_all [Nat.even_iff] <;> omega
  rw [a];unfold shortcutStep;split <;> simp_all [Nat.even_iff] <;> omega
theorem blocks {b : ℕ} (pos : 0<b) (bad : Least (4*b-1)) : ¬Dips b := by
  rintro ⟨j,fits,smaller⟩
  have low:=bad.2.2 _ fits smaller
  have initial : ReachesOne (9*b-1) := (share (y:=shortcutStep^[j] (9*b-1)) ⟨j,0,rfl⟩).mpr low
  exact bad.2.1 ((four pos).mpr initial)

theorem of_selection (selected : Selection) {extra : ℕ→Prop} {b : ℕ} (mark : Mark extra b) (large : cap*pin<b) :
    ¬Least (4*b-1) := by
  intro bad
  have bp : 0<b := by omega
  have nodip:=blocks bp bad
  have row:=mark.1.1
  obtain ⟨h,guard,unpaid,five,⟨z,picked,used,cap'⟩,owner_large,fail⟩:=OriginalMarkedOwner.owner mark large
  obtain ⟨w,hit,head,form,_⟩:=Row314CompFiveLocate.pick_spec (h/8)
  obtain rfl : z=w :=Option.some.inj (picked.symm.trans hit)
  have exact : value z.claim.form z.parameter=parent h := by rw [form];unfold parent;omega
  have graph:=OriginalNativeOwnerGraph.terminal OriginalOwnerSegments.audit used row nodip z.claim head
  rw [exact] at graph
  have rich:=OriginalNativeOwnerTable.room (selected _ _ picked)
  have pos : 0<parent h :=by unfold parent;omega
  have smaller : parent h<b := by
    by_contra! contrary
    have left:=Nat.mul_lt_mul_of_pos_right rich pos
    have right:=Nat.mul_le_mul_left 64 contrary
    omega
  rcases fail with l|r
  · exact l (bad.2.2 _ pos (by omega))
  · exact r ((four pos).mp (bad.2.2 _ (by omega) (by omega)))
#print axioms of_selection
end CollatzConjecture.OriginalOwnerPhysicalCorner
