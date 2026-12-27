import Collatz.Community.Ledger.WalletHalfProtectedBook
import Collatz.Community.Ledger.WalletNinefoldMiddleProtection
import Collatz.Community.Ledger.OriginalAllPhysicalGate
import Collatz.Community.Ledger.OriginalOneOwnerPhase
namespace CollatzConjecture.WalletHalfNativeSurface
open WalletHalfProtectedBook (B O Hard Opens R rows)
open WalletNinefoldMiddleBook (c1958_91090 hard phases)
open OriginalOwnerPhysicalCorner (Least)
open OriginalMarkedOwner (Mark tariff)
open OriginalRoot1958Contacts (owner buyer)
open Row314CommonRank (parent Guard Paid)
open ThreeHeightSixGateCertificates (value)
open Row314TwoFamilyIndependentPointed (Keep)
open private share from Collatz.Community.Ledger.OriginalOwnerPhysicalCorner
local notation "T" =>shortcutStep
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000
private theorem covered (u : ℕ) (sel : u%3=1) (keep : Keep (O u)) : Hard u ∨ Opens u :=by
  have mem : c1958_91090∈hard :=List.mem_cons_of_mem _ (List.mem_cons_self ..)
  obtain ⟨p,here,hit⟩:=WalletNinefoldMiddleProtection.trace mem u keep
  have audit : (phases c1958_91090).all (fun v=> rows.any (fun r=>decide (r.raw=v)))=true :=by decide +kernel
  obtain ⟨r,bk,eq⟩:=List.any_eq_true.mp (List.all_eq_true.mp audit _ here)
  exact WalletHalfProtectedBook.receipt r bk u sel ((of_decide_eq_true eq).symm ▸ hit)

theorem marked {extra : ℕ→Prop} {a b : ℕ} (least : Least a) (mark : Mark extra b)
    (failed : ¬ReachesOne b ∨ ¬ReachesOne (9*b-1))
    (row : b%9216=8146) (gap : 2*b<a) :
    ∃ h u,Guard h ∧ ¬Paid tariff h ∧ parent h=O u ∧ b=B u ∧ Hard u :=by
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
  have kept : Keep (parent h) :=by
    rcases unpaid.1 with ⟨even,_⟩|⟨_,ok⟩
    · omega
    · exact ok
  have sel : z.parameter%3=1 :=OriginalOneOwnerPhase.selected (h/8) z picked id
  have pure : parent h=O z.parameter :=ownerEq
  rw [pure] at kept
  refine ⟨h,z.parameter,guard,noPay,pure,buyEq,?_⟩
  rcases covered _ sel kept with remaining|⟨n,np,nb,labels⟩
  · exact remaining
  exfalso
  have eb : b=B z.parameter :=buyEq
  have good : ReachesOne n :=least.2.2 _ np (nb.trans_lt (eb ▸ gap))
  have inv (x : ℕ) : ReachesOne x↔ReachesOne (T x) :=
    (reachesOne_iff_shortcut x).trans ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut _).symm)
  rcases labels ReachesOne inv with o|f
  · have ownerOK:=o.mpr good
    obtain ⟨lpos,less⟩:=OriginalRoot1958Contacts.lower z.parameter
    have low:=least.2.2 _ lpos (less.trans (buyEq ▸ (show b<a by omega)))
    have lowerGood:= (share (y:=T^[9] (value owner z.parameter)) ⟨9,0,rfl⟩).mpr low
    rw [ownerEq] at bad
    exact bad.elim (fun fail=>fail lowerGood) (fun fail=>fail ownerOK)
  · exact upperBad (eb.symm ▸ f.mpr good)

#print axioms covered
#print axioms marked
end CollatzConjecture.WalletHalfNativeSurface
