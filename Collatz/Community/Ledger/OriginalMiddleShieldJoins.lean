import Collatz.Community.Ledger.OriginalMiddleShieldArithmetic
namespace CollatzConjecture.OriginalMiddleShieldJoins
open ThreeHeightSixGateCertificates (value)
open OriginalMiddleShieldArithmetic (t b d)
open Function
set_option maxHeartbeats 1500000

private theorem from_hits {x y i j : ℕ} (lo : ReachesOne (shortcutStep^[i] x))
    (hi : ReachesOne (shortcutStep^[j] y)) : OriginalPhysicalComponents.Joined x y :=by
  obtain ⟨a,aq⟩:=(reachesOne_iff_shortcut _).mp lo
  obtain ⟨c,cq⟩:=(reachesOne_iff_shortcut _).mp hi
  exact ⟨a+i,c+j,by rw [iterate_add_apply,iterate_add_apply,aq,cq]⟩

private theorem upper_route {x y z : ℕ}
    (lo : shortcutStep^[11] x=shortcutStep^[10] y) (hi : shortcutStep^[23] x=shortcutStep^[26] z) :
    OriginalPhysicalComponents.Joined y z :=by
  have seg:=congrArg (fun a : ℕ=>shortcutStep^[12] a) lo.symm
  change shortcutStep^[12] (shortcutStep^[10] y)=shortcutStep^[12] (shortcutStep^[11] x) at seg
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply] at seg
  exact ⟨22,26,seg.trans hi⟩

private theorem left_form (q : ℕ) : value OriginalRoot1958Contacts.buyer (1+3*t q)=value b q :=by
  change 91090+165888*(1+3*(762426+1048576*q))=379432229842+521838526464*q
  omega
private theorem right_form (q : ℕ) : value OriginalRoot1958Contacts.owner (1+3*t q)=1156402+2239488*t q :=by
  change 409906+746496*(1+3*t q)=_;ring

theorem contacts {a : ℕ} (q : ℕ) (room : 2*value b q<a) (least : ∀ n,0<n → n<a → ReachesOne n) :
    OriginalPhysicalComponents.Joined (1156402+2239488*t q) (value d q) ∧
    OriginalPhysicalComponents.Joined (9*(1156402+2239488*t q)-1) (9*value d q-1) :=by
  have base:=OriginalRoot1958Contacts.lower (1+3*t q)
  rw [right_form q,left_form q] at base
  obtain ⟨pd,sd⟩:=OriginalMiddleShieldArithmetic.lower q
  constructor
  · apply from_hits (i:=9) (j:=33)
    · exact least _ base.1 (base.2.trans (by omega))
    · exact least _ pd (sd.trans_lt room)
  · have hi:=OriginalRoot1958Contacts.contact (1+3*t q)
    rw [left_form q,right_form q] at hi
    exact upper_route (x:=9*value b q-1) hi (OriginalMiddleShieldArithmetic.contact q)
#print axioms contacts
end CollatzConjecture.OriginalMiddleShieldJoins
