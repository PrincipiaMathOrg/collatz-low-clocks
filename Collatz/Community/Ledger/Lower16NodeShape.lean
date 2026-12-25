import Collatz.Community.Ledger.Lower16LockGraph
import Collatz.Community.Ledger.Lower16LockPhysical
import Collatz.Community.Ledger.Lower16FootException
import Collatz.Community.Ledger.Row314CostedPointed

namespace CollatzConjecture.Lower16NodeShape
open Lower16LockData (target bad)
open Row314GraphModularAvoid (In Safe)
open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopeFootprint (primitiveForms primitiveForm)
open ThreeHeightSixGateCertificates (value Avoids Form)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CommonRank (parent)
open Row314CompFiveLocate (pick pick_spec)
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

def edgeValid (f : Form) := decide (Avoids f.constant f.slope target.2 target.1) ||
  decide (f.constant=16715239570 ∧ f.slope=39182082048)
def special (n : Node) := (primitiveForms n.edges).all edgeValid && n.deps.all (fun j=>(bad j).isEmpty)
private theorem check : (Row314CompFiveGraph.book.get 1156).all special=true :=by decide +kernel
private theorem mask {i u c : ℕ} (used : Row314CompFiveGraph.Used i u c) (lock : In target c) :
    ∃ r∈bad i, In r u :=by
  by_contra! off
  exact Row314GraphModularAvoid.safe Lower16LockGraph.audit used off lock

theorem form {u c : ℕ} (used : Row314CompFiveGraph.Used 1156 u c) (lock : In target c) :
    c=16715239570+39182082048*u :=by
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

theorem narrowed {k : ℕ} (keep : Lower16LockPhysical.Keep (11298484018+13759414272*k)) :
    k%256=110 :=by
  let b:=11298484018+13759414272*k
  have inCell : Lower16FootException.cells.hit b=true := by
    change decide (b%13759414272=11298484018%13759414272)=true
    apply decide_eq_true
    dsimp [b]
    omega
  have ft : Row314FootRank.Foot b :=by
    rcases keep with (base|⟨t,dt,_⟩|⟨t,dt,_⟩)
    · rcases base with ft|low|bad
      · exact ft
      · exact False.elim (Lower16FootException.noLow inCell low)
      · exact False.elim bad
    · change 11298484018+13759414272*k=82+288*(127+288*t) at dt
      omega
    · change 11298484018+13759414272*k=82+288*(1007+1728*t) at dt
      omega
  have phase:=Lower16FootException.foot_mode inCell ft
  dsimp [b] at phase
  omega

theorem source {h c : ℕ} (five : h%8=7) (hit : Row314CostedPointed.terminal h c)
    (lock : In target c) (keep : Lower16LockPhysical.Keep (parent h)) :
    ∃ z q, pick (h/8)=some q ∧ q.index=1156 ∧ q.parameter=56740+131072*z ∧
      c=2223208050643090+5135673858195456*z ∧ parent h=1524834053938+3522410053632*z :=by
  obtain ⟨q,selection,hd,physical,_⟩:=pick_spec (h/8)
  obtain ⟨z,select,used,_⟩:=hit
  rw [selection] at select
  cases select
  obtain ⟨r,mem,phase⟩:=mask used lock
  have pp : parent h=2098+2304*(h/8) :=by unfold parent;omega
  by_cases atNode : q.index=1156
  · have on := form (atNode ▸ used) lock
    rw [atNode] at mem hd
    change r∈([(420,512)] : List (ℕ×ℕ)) at mem
    simp only [List.mem_singleton] at mem
    subst r
    change q.parameter%512=420%512 at phase
    let k:=q.parameter/512
    have reb : q.parameter=420+512*k :=by dsimp [k];omega
    have headerOK : (Row314CompFiveData.header 1156).all (fun x=>decide
        (x.form.constant=11464498 ∧ x.form.slope=26873856))=true :=by decide +kernel
    rw [hd] at headerOK
    obtain ⟨a,s⟩:=of_decide_eq_true headerOK
    have owner : parent h=11298484018+13759414272*k :=by
      rw [pp,←physical]
      unfold value
      rw [a,s,reb]
      ring
    have small:=narrowed (owner ▸ keep)
    refine ⟨k/256,q,selection,atNode,?_,?_,?_⟩ <;> omega
  · have impossible:=Lower16LockPhysical.physical atNode hd mem phase
    rw [physical,←pp] at impossible
    exact False.elim (Lower16LockPhysical.not_keep (by unfold parent;omega) impossible keep)
theorem selected {h c : ℕ} (five : h%8=7) (hit : Row314CostedPointed.terminal h c)
    (lock : In target c) (keep : Lower16LockPhysical.Keep (parent h)) :
    ∃ z, c=2223208050643090+5135673858195456*z ∧ parent h=1524834053938+3522410053632*z :=by
  obtain ⟨z,_,_,_,_,eq,ow⟩:=source five hit lock keep
  exact ⟨z,eq,ow⟩
#print axioms source
#print axioms form
#print axioms narrowed
#print axioms selected
end CollatzConjecture.Lower16NodeShape
