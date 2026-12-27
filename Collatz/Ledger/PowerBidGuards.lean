import Collatz.Ledger.PowerOwnerBids

/-!
# Which H5 owners cannot reopen a protected address

Test against every root flag in the backward mask, independently of
which real payment a previous rank happened to select. The same graph
forbids any requested terminal on a depth-12 Shield progression.
-/
namespace CollatzConjecture.PowerBidGuards
open PowerOwnerBids (Selected Request Cut weight key)
open PowerDirectPullback (At Flag)
open PowerDepth12Separation (Clear)
open PowerDepth13Money (Slice)
open PowerDirectForest (Outside Large)
open PowerOwnerRelease (price)
open Row314CompFiveLocate (pick_spec)
open Row314CommonRank (parent Guard)
open Row314CriticalTransfer (Active)
open ThreeHeightSixGateCertificates (value Form Avoids)
open PowerThreadPair (Marked)
set_option maxRecDepth 66000
set_option maxHeartbeats 54000000
set_option exponentiation.threshold 8192

def residues : List ℕ := [2098,4402,6706,11314,13618,25138,29746,32050,34354,36658,38962,43570,45874,48178,50482,52786,55090,57394,59698,62002,64306,66610,68914,71218,73522,75826,78130,80434,82738,85042,87346,89650,91954,96562,98866,101170,103474,105778,110386,112690,114994,117298,119602,121906,124210,126514,128818,133426,135730,138034,140338,142642,147250]

def Allowed (x : ℕ) := x%147456∈residues
def Safe (U : ℕ → Prop) := ∀ x, U x → Allowed x

private def test (r : Flag) (a : ℕ) :=
  decide (Avoids (value r.form r.residue) (r.form.slope*r.period) 147456 a)

private theorem checked : PowerDepth13Graph.rows.all
    (fun t => residues.all (test t))=true := by decide +kernel

variable {U : ℕ → Prop} {h b d x u : ℕ}

theorem away {p : Form} (hit : At PowerDepth13Graph.rows p u) : ¬Allowed (value p u) := by
  obtain ⟨t,mem,rfl,r⟩:=hit
  intro inc
  have avoid:=of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp checked t mem) _ inc)
  have eq : value t.form u ≡ value t.form t.residue [MOD t.form.slope*t.period] :=
    (r.mul_left' t.form.slope).add_left t.form.constant
  have l:=Nat.gcd_dvd_left (t.form.slope*t.period) 147456
  have g:=Nat.gcd_dvd_right (t.form.slope*t.period) 147456
  exact avoid ((eq.of_dvd l).symm.trans (Nat.mod_mod_of_dvd (value t.form u) g).symm)

private theorem large {c : ℕ} (l : Large c) :
    ∃ m a, (m,a)∈PowerDirectMask.charts ∧ c%m=a := by
  rcases l with ⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩
  · exact ⟨21134460321792,5889309568786,by decide +kernel,Nat.add_mul_mod_self_left _ _ _⟩
  · exact ⟨95105071448064,94535906117266,by decide +kernel,Nat.add_mul_mod_self_left _ _ _⟩
  · exact ⟨427972821516288,425411577527698,by decide +kernel,Nat.add_mul_mod_self_left _ _ _⟩
  exact ⟨760840571584512,756287248938130,by decide +kernel,Nat.add_mul_mod_self_left _ _ _⟩

theorem request (s : Safe U) (r : Request U h d) :
    ¬Slice d ∧ Outside d ∧ ¬Clear d := by
  obtain ⟨⟨scope,five,_⟩,⟨z,sel,used,_⟩,_⟩:=r
  obtain ⟨w,picked,idx,physical,_⟩ := pick_spec (h/8)
  have same : z=w := Option.some.inj (sel.symm.trans picked)
  subst z
  have link : value w.claim.form w.parameter=parent h :=
    physical.trans (Row314OwnTwoLift.compFive_parent five).symm
  have side : value w.claim.form w.parameter%2304=2098 := by rw [link]; unfold parent; omega
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro hit
    obtain ⟨atNode,_⟩:=PowerDepth13Graph.trace PowerDepth13Graph.safe hit used idx
    exact away atNode (link.symm ▸ s _ scope)
  · intro chart
    unfold PowerGate504Demand.InChart at chart
    exact PowerGate504Mask.no_use (by omega) used
  · intro hit
    obtain ⟨m,a,mem,res⟩:=large hit
    exact PowerDirectPullback.root PowerDirectMask.outside
      (PowerDirectPullback.trace PowerDirectMask.safe mem res used idx) side
  rintro ⟨⟨m,a⟩,mem,res⟩
  exact PowerDirectPullback.root (by rfl)
    (PowerDirectPullback.trace PowerDepth12Separation.safe mem res used idx) side

theorem fixed_clear (s : Safe U) (one : d%576=82) (hit : Clear d) :
    key U d = price d := by
  rcases PowerOwnerBids.chosen U d with eq|⟨h,rfl,sel,_⟩|⟨h,r,_⟩
  · exact eq
  · have five:=sel.2.1
    unfold parent at one
    omega
  exact ((request s r).2.2 hit).elim

theorem retain (s : Safe U) (a : Active (weight U) d) :
    ¬Slice d ∧ Outside d := by
  rcases PowerOwnerBids.cases_at a with ⟨_,l⟩|⟨h,r,_⟩
  · exact ⟨fun e => PowerReleasedFrontier.closed d e l.flip.active,
      PowerStockShield.outside l.flip.active⟩
  have keep:=request s r
  exact ⟨keep.1,keep.2.1⟩

theorem prior (s : Safe U) (a : Active (weight U) d) (hit : Clear d) :
    Active price d :=
  (PowerOwnerBids.stay a (fixed_clear s (PowerOwnerBids.address a).1 hit)).flip.active

#print axioms checked
#print axioms away
#print axioms request
#print axioms fixed_clear
#print axioms retain
#print axioms prior
end CollatzConjecture.PowerBidGuards
