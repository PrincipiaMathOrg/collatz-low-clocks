import Collatz.Ledger.Row314NestedOriginAudit
import Collatz.Ledger.Row314NestedSiblingRule

namespace CollatzConjecture.Row314ActualTerminalBounds
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header)
open Row314OwnTwoLift (OwnOne)
open Row314CommonRank (Guard parent)
open Row314NestedSiblingRule (Base Mark)
open Row314BatchSiblingCircuits (stock)
open Row314NestedOriginAudit (Safe)
open private Cost ValidEdge from Collatz.Community.Ledger.Row314EnvelopePaths
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch
open private offset stride rebase_at cost_at from Collatz.Community.Ledger.Row224HeightThreeDAG
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private live_of_guard ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

def lower (f g : Form) (k : ℕ) : Bool :=
  decide (f.constant≤k*g.constant ∧ f.slope≤k*g.slope)

def edgeTest (d : Claim) (e : Edge) : Bool :=
  lower d.form e.gate.form (if e.prior.isNone then 5 else 1)

def test (n : Node) : Bool := n.edges.all (edgeTest n.claim)

theorem lower_at {f g : Form} {k : ℕ} (ok : lower f g k=true) (u : ℕ) : value f u≤k*value g u := by
  obtain ⟨b,s⟩ := of_decide_eq_true ok
  unfold value
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_le_add b (Nat.mul_le_mul_right u s)

/-- A reference never shrinks from the physical owner to its child. The only
factor five is paid once, at the last primitive edge of the actual path. -/
theorem bounds (safe : Safe test book) {i u c : ℕ} (used : Used i u c) :
    ∀ {d : Claim}, header i=some d →
      OwnOne c ∧ c≤d.fee*value d.form u ∧ value d.form u≤5*c := by
  induction used with
  | @primitive i u n e found mem bare =>
    intro d hdr
    have valid : n.Valid header i := by simpa using book.valid i n found
    have agree := matches_eq valid.1 hdr
    subst d
    obtain ⟨_,_,_,_,edges,_⟩ := valid
    obtain ⟨_,_,cost⟩ : ValidEdge n.claim (n.claims header) e :=
      of_decide_eq_true (List.all_eq_true.mp edges e mem)
    simp only [Cost,bare] at cost
    obtain ⟨row,flat,apart,b,s⟩ := cost
    have lim := List.all_eq_true.mp (safe _ _ found) e mem
    refine ⟨⟨mod_val _ u _ _ row flat,avoids_at apart u⟩,?_,?_⟩
    · simpa using cost_at (f:=n.claim.form) (g:=e.gate.form) (fee:=n.claim.fee)
        (cost:=1) u (by simpa using b) (by simpa using s)
    · exact lower_at (by simpa [edgeTest,bare] using lim) u
  | @via i u n e k dst j c found mem ref dep _ child _ ih =>
    intro d hdr
    have valid : n.Valid header i := by simpa using book.valid i n found
    have agree := matches_eq valid.1 hdr
    subst d
    obtain ⟨_,_,_,_,edges,_⟩ := valid
    obtain ⟨_,_,cost⟩ : ValidEdge n.claim (n.claims header) e :=
      of_decide_eq_true (List.all_eq_true.mp edges e mem)
    simp only [Cost,ref,dep] at cost
    obtain ⟨reb,b,s⟩ := cost
    obtain ⟨own,budget,size⟩ := ih child
    rw [rebase_at reb u] at budget size
    have lim := List.all_eq_true.mp (safe _ _ found) e mem
    have first : value n.claim.form u≤value e.gate.form u := by
      simpa using lower_at (k:=1) (by simpa [edgeTest,ref] using lim) u
    exact ⟨own,budget.trans (cost_at u b s),first.trans size⟩

theorem outside_stock {c : ℕ} (own : OwnOne c) (off : ¬Row314FootRank.Foot c) :
    2^128*c ≤ stock c := by
  obtain ⟨h,addr,gd⟩ := ownOne_admissible c own
  have live : ThreeRow224Price.Live c := by rw [addr]; exact live_of_guard gd
  have row := own.1
  have outside : ¬Row314TwoFamilyIndependentFootprints.Shield c := fun sh =>
    off (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset sh))
  change _ ≤ ThreeRow314Price.weight ThreeRow224Closed.scale _ _ c
  rw [ThreeRow314Price.at_open314 live (by omega),Row314TwoFamilyPrice.off_six _ (by omega),
    Row314FlexiblePrice.at_grade _ row outside]
  have grade := Row314OwnOneFullGradeTable.positive (Row314FootRank.idx c)
  exact Nat.mul_le_mul_right c (Row314FootRank.factor_mono (a:=1) grade)

theorem mark_used (safe : Safe test book) {extra : ℕ → Prop}
    (inc : ∀ h, Row314BatchPointed.Extra h → extra h) {h i z c : ℕ} {d : Claim}
    (gd : Guard h) (res : Base extra h) (five : h%8=7)
    (chosen : Row314CompFiveLocate.pick (h/8)=some ⟨i,d,z⟩) (used : Used i z c)
    (off : ¬Row314FootRank.Foot c) : Mark extra c := by
  obtain ⟨_,selected,hdr,addr,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  obtain ⟨own,budget,size⟩ := bounds safe used hdr
  have phys : value d.form z=parent h := addr.trans (by unfold parent; omega)
  rw [phys] at budget size
  have old : Row314BatchPointed.Residual h :=
    ⟨res.1,res.2.1,res.2.2.1,res.2.2.2.1,fun p => res.2.2.2.2 (inc h p)⟩
  refine ⟨own,h,gd,res,five,⟨⟨i,d,z⟩,chosen,used,budget⟩,?_⟩
  have cut := Row314BatchSiblingCircuits.fiveUpper gd old five
  have low := outside_stock own off
  change stock (parent h) ≤ stock c
  omega

#print axioms bounds
#print axioms outside_stock
#print axioms mark_used
end CollatzConjecture.Row314ActualTerminalBounds
