import Collatz.Community.Ledger.Lower16OwnerOldPaid
namespace CollatzConjecture.Lower16FundedShieldAPI
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314FootRank (CompanionBook)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314CarrySix (Edge Book)
open Row314RebookCompSix (seeds)
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def Fits (a s : ℕ) (f : Form) (u m : ℕ) := a=f.constant+f.slope*u ∧ s=f.slope*m
instance (a s : ℕ) (f : Form) (u m : ℕ) : Decidable (Fits a s f u m) :=by unfold Fits;infer_instance
theorem actual {a s f u m} (ok : Fits a s f u m) (t : ℕ) : a+s*t=value f (u+m*t) :=by
  obtain ⟨a,s⟩:=ok
  unfold value
  rw [a,s];ring
def Address (a s m r : ℕ) := a%m=r ∧ s%m=0
instance (a s m r : ℕ) : Decidable (Address a s m r) :=by unfold Address;infer_instance
theorem addr {a s m r} (ok : Address a s m r) (t : ℕ) : (a+s*t)%m=r :=by
  obtain ⟨a1,s1⟩:=ok
  rw [Nat.add_mod,Nat.mul_mod,s1,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,a1]
theorem ticket {rs : List Row314FootOne.Ticket} (used : Row314TwoFamilyIndependentOne.Used rs) (i : ℕ)
    (idx : i<rs.length) (a s u m : ℕ) (six : Address a s 4608 946)
    (ok : Fits a s rs[i].gate.form u m) (t : ℕ) : CheapSix (a+s*t) :=
  .inl ⟨addr six t,rs,used,rs[i],List.getElem_mem _,u+m*t,actual ok t⟩
theorem middle {gs : List Gate} {f : Form} (book : Book f gs) (i : ℕ) (idx : i<gs.length)
    (a s u m : ℕ) (six : Address a s 4608 946)
    (ok : Fits a s gs[i].form u m) (t : ℕ) : CheapSix (a+s*t) :=
  .inr (.inl ⟨addr six t,_,⟨f,gs,book,gs[i],List.getElem_mem _,u+m*t,rfl,actual ok t⟩⟩)
theorem seeded {gs : List Gate} {f : Form} (book : Book f gs) (comp : CompanionBook gs)
    (diff : seeds gs≠seeds Row314FootRank.b81_28) (i : ℕ) (idx : i<gs.length)
    (a s u m oa os : ℕ) (one : Address a s 576 82)
    (gate : Fits a s gs[i].form u m) (owner : Fits oa os f u m)
    (cheap : ∀ t,CheapSix (oa+os*t)) (t : ℕ) : Shield (a+s*t) :=by
  have edge : Edge (oa+os*t) (a+s*t) :=
    ⟨f,gs,book,gs[i],List.getElem_mem _,u+m*t,actual owner t,actual gate t⟩
  have old : Row314RebookedFootprints.Shield (a+s*t) :=by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨addr one t,gs,comp,diff,gs[i],List.getElem_mem _,?_⟩
    rw [actual gate t];simp [value]
  exact .seed old (.inr ⟨_,cheap t,edge⟩)
#print axioms seeded
#print axioms middle
#print axioms ticket
end CollatzConjecture.Lower16FundedShieldAPI
