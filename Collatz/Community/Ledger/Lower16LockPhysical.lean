import Collatz.Community.Ledger.OriginalH1DeepOwnerMask
import Collatz.Community.Ledger.Lower16LockData
import Collatz.Community.Ledger.Row314CompFiveHeaders
namespace CollatzConjecture.Lower16LockPhysical
open HeavyLockOwnerCover (apart apart_sound certified_hit)
open HeavyLockRawGraphData (Entry Book bad)
open Lower16LockData (table)
open OriginalH1DeepOwnerMask (cells noFoot noLow)
open Row314CompFiveData (header)
open ThreeHeightSixGateCertificates (value)
set_option maxRecDepth 30000
def owners : List (ℕ × ℕ) := [(611620786,1146617856),(6072106546,27518828544),(24417992242,27518828544),(17740274482,27518828544),(32929714,35831808),(431488306,6879707136),(11960909362,27518828544),(790480306,2293235712)]
def On (b : ℕ):=∃ x∈owners, ∃ k, b=x.1+x.2*k
abbrev P (t : ℕ):=82+288*t
def good (x : ℕ × ℕ):=apart x.1 x.2 2098 2304 || (cells.covers x.1 x.2 &&
    apart x.1 x.2 (P 127) (288*288) && apart x.1 x.2 (P 1007) (288*1728))
theorem checked : owners.all good=true :=by decide +kernel
abbrev Keep := Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors (fun _=>False)
theorem not_keep {b : ℕ} (addr : b%2304=2098) (on : On b) : ¬Keep b :=by
  obtain ⟨x,mem,k,rfl⟩:=on
  have hz : (x.1+x.2*k)%x.2=x.1%x.2 :=by simp [Nat.add_mod]
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked x mem) with dis|yes
  · exact False.elim (Bool.noConfusion ((apart_sound hz (show (x.1+x.2*k)%2304=2098%2304 from addr)).symm.trans dis))
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp yes
  obtain ⟨hit,off⟩:=Bool.and_eq_true_iff.mp a
  have h:=certified_hit cells hit k
  rintro (base|⟨t,eqn,_⟩|⟨t,eqn,_⟩)
  · rcases base with foot|low|bad
    · exact noFoot h foot
    · exact noLow h low
    · exact bad
  · change x.1+x.2*k=P (127+288*t) at eqn
    have e : (x.1+x.2*k)%(288*288)=P 127%(288*288) :=by rw [eqn];unfold P;omega
    exact Bool.noConfusion ((apart_sound hz e).symm.trans off)
  · change x.1+x.2*k=P (1007+1728*t) at eqn
    have e : (x.1+x.2*k)%(288*1728)=P 1007%(288*1728) :=by rw [eqn];unfold P;omega
    exact Bool.noConfusion ((apart_sound hz e).symm.trans b)
def agrees (e : Entry) : Bool :=
  decide (e.index=1156) || ((header e.index).any (fun c=>decide (c.form.constant=e.base ∧ c.form.slope=e.stride)) &&
    decide ((e.base+e.stride*e.residue,e.stride*e.period)∈owners))
private theorem recorded : table.all agrees=true := by decide +kernel
theorem physical {i u : ℕ} {c : Row314EnvelopePaths.Claim}
    (other : i≠1156) (hd : header i=some c) {ray : ℕ × ℕ} (mem : ray∈bad table i)
    (res : u%ray.2=ray.1%ray.2) :
    On (value c.form u) := by
  delta HeavyLockRawGraphData.bad at mem
  cases eqn : table.get i with
  | none => simp [eqn] at mem
  | some e =>
    have h:=HeavyLockRawGraphData.locate table (recorded) eqn
    rcases Bool.or_eq_true_iff.mp h.1 with ex|normal
    · exact False.elim (other (h.2.trans (of_decide_eq_true ex)))
    obtain ⟨good,item⟩:=Bool.and_eq_true_iff.mp normal
    rw [←h.2,hd] at good
    have shapes : c.form.constant=e.base ∧ c.form.slope=e.stride := of_decide_eq_true good
    simp only [eqn,List.mem_singleton] at mem
    subst ray
    change u%e.period=e.residue%e.period at res
    have bound : e.residue < e.period := by
      have table_good : table.all (fun e=>decide (e.residue < e.period))=true := by decide +kernel
      exact of_decide_eq_true (HeavyLockRawGraphData.locate _ table_good eqn).1
    rw [Nat.mod_eq_of_lt bound] at res
    refine ⟨_,of_decide_eq_true item,u/e.period,?_⟩
    unfold value
    rw [shapes.1,shapes.2]
    have ue : u=e.residue+e.period*(u/e.period) := by rw [←res]; exact (Nat.mod_add_div ..).symm
    calc e.base+e.stride*u = e.base+e.stride*(e.residue+e.period*(u/e.period)) := congrArg (fun x=>e.base+e.stride*x) ue
         _ = _ := by ring
#print axioms physical
#print axioms not_keep
end CollatzConjecture.Lower16LockPhysical
