import Collatz.Community.Ledger.Lower16ThirdGraph
import Collatz.Community.Ledger.Lower16ThirdCost
import Collatz.Community.Ledger.HeavyLockOriginalPrice
namespace CollatzConjecture.Lower16ThirdRetained
open Lower16ThirdGraph (target bad)
open Lower16ThirdSiblingExact (G)
open Lower16SiblingPrice (O)
open Row314GraphModularAvoid (In)
open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopeFootprint (primitiveForms primitiveForm)
open ThreeHeightSixGateCertificates (value Avoids Form)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CommonRank (parent)
open Row314CompFiveLocate (pick pick_spec)
open HeavyLockOriginalPrice (Mark cost)
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
def edgeValid (f : Form) := decide (Avoids f.constant f.slope target.2 target.1) ||
  decide (f.constant=16490258002 ∧ f.slope=38654705664)
def special (n : Node) := (primitiveForms n.edges).all edgeValid && n.deps.all (fun j=>(bad j).isEmpty)
private theorem check : (Row314CompFiveGraph.book.get 1156).all special=true :=by decide +kernel
private theorem mask {i u c : ℕ} (used : Row314CompFiveGraph.Used i u c) (lock : In target c) :
    ∃ r∈bad i, In r u :=by
  by_contra! off
  exact Row314GraphModularAvoid.safe Lower16ThirdGraph.audit used off lock

theorem form {u c : ℕ} (used : Row314CompFiveGraph.Used 1156 u c) (lock : In target c) :
    c=16490258002+38654705664*u :=by
  cases used with
  | primitive found mem bare =>
    have ok:=check
    rw [found] at ok
    obtain ⟨gs,_⟩:=Bool.and_eq_true_iff.mp ok
    have member := List.mem_filterMap.mpr ⟨_,mem,show primitiveForm _=some _ by unfold primitiveForm;rw [bare]⟩
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp gs _ member) with off|right
    · exact False.elim (avoids_at (of_decide_eq_true off) _ (show _%target.2=target.1 from lock))
    · obtain ⟨a,b⟩:=of_decide_eq_true right
      unfold value
      rw [a,b]
  | via found _ _ _ member _ rec =>
    have ok:=check
    rw [found] at ok
    obtain ⟨_,deps⟩:=Bool.and_eq_true_iff.mp ok
    have no:=List.isEmpty_iff.mp (List.all_eq_true.mp deps _ member)
    obtain ⟨r,found,_⟩:=mask rec lock
    rw [no] at found
    contradiction


theorem retained {extra : ℕ→Prop} {z : ℕ} (phase : z%129140163=76024744) : ¬Mark extra (G z) :=by
  rintro ⟨_,h,guard,_,five,⟨q,pickq,term,_⟩,costly⟩
  have locked : In target (G z) :=by
    have eq : z=76024744+129140163*(z/129140163) :=by omega
    change (2193284489633362+5066549580791808*z)%764411904=720723538
    rw [eq];omega
  obtain ⟨_,member,_⟩:=mask term locked
  have i : q.index=1156 :=by
    by_contra diff
    simp [bad,diff] at member
  have got:=form (i ▸ term) locked
  have u : q.parameter=56740+131072*z :=by unfold G at got;omega
  obtain ⟨p,selected,header,physical,_⟩:=pick_spec (h/8)
  rw [pickq] at selected
  cases selected
  have headerOK : (Row314CompFiveData.header 1156).all (fun x=>decide
        (x.form.constant=11464498 ∧ x.form.slope=26873856))=true :=by decide +kernel
  rw [i] at header
  rw [header] at headerOK
  obtain ⟨a,s⟩:=of_decide_eq_true headerOK
  have oo : parent h=O z :=by
    have pp : parent h=2098+2304*(h/8) :=by unfold parent;omega
    rw [pp,←physical];unfold value O;rw [a,s,u];ring
  exact (Lower16ThirdCost.iff_fit (L:=ThreeRow224Closed.scale) oo guard).mp costly phase

#print axioms retained
end CollatzConjecture.Lower16ThirdRetained
