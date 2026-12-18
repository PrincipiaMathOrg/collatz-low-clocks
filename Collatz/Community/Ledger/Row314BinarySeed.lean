import Collatz.Community.Ledger.Row314MiddleFootprints

namespace CollatzConjecture.Row314BinarySeed
open ThreeHeightSixGateCertificates (Gate Form value)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314FootOne (Ticket)
open Row314RebookCompSix (seeds)
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem seed {f : Form} {gs : List Gate} {ts : List Ticket}
    (bk : Row314CarrySix.Book f gs) (cp : Row314FootRank.CompanionBook gs)
    (tk : Row314TwoFamilyIndependentOne.Used ts)
    (i j : ℕ) (hi : i<gs.length) (hj : j<ts.length)
    (diff : seeds gs≠seeds Row314FootRank.b81_28)
    (o p u v a s : ℕ)
    (arith :
      a = gs[i].form.constant+gs[i].form.slope*o ∧ s = gs[i].form.slope*p ∧
      f.constant+f.slope*o = ts[j].gate.form.constant+ts[j].gate.form.slope*u ∧
      f.slope*p = ts[j].gate.form.slope*v ∧
      (f.constant+f.slope*o)%4608=946 ∧ (f.slope*p)%4608=0 ∧
      a%576=82 ∧ s%576=0) : ∀ m, Shield (a+s*m) := by
  intro m
  obtain ⟨ha,hs,hu,hv,hc,hp,ho,hr⟩:=arith
  have eq : a+s*m=value gs[i].form (o+p*m) := by
    rw [ha,hs];unfold value;ring
  have te : value f (o+p*m)=value ts[j].gate.form (u+v*m) := by
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc,hu,hv]
    ring
  have six : value f (o+p*m)%4608=946 := by
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc,Nat.add_mod,Nat.mul_mod,hc,hp];simp
  have one : (a+s*m)%576=82 := by rw [Nat.add_mod,Nat.mul_mod,ho,hr];simp
  have legacy : Row314RebookCompSix.LegacyH1 (a+s*m) := by
    refine ⟨one,gs,cp,diff,gs[i],List.getElem_mem _,?_⟩
    rw [eq];unfold value;simp
  have cheap : CheapSix (value f (o+p*m)) :=
    .inl ⟨six,ts,tk,ts[j],List.getElem_mem _,u+v*m,te⟩
  have edge : Row314CarrySix.Edge (value f (o+p*m)) (a+s*m) :=
    ⟨f,gs,bk,gs[i],List.getElem_mem _,o+p*m,rfl,eq⟩
  exact .seed (.seed (.inl legacy)) (.inr ⟨_,cheap,edge⟩)
#print axioms seed
end CollatzConjecture.Row314BinarySeed
