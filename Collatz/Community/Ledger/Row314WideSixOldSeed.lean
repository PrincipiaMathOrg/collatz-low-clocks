import Collatz.Community.Ledger.Row314CarrySixShield

namespace CollatzConjecture.Row314WideSixOldSeed
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314FootRank (CompanionBook b81_28)
open Row314WideSix (Chosen)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private def reading (g : Gate) : Bool :=
  decide (g.form.slope%576=0 ∧ g.form.constant%576≠82) ||
    b81_28.any (fun x => decide (g.form.slope%x.form.slope=0 ∧
      g.form.constant%x.form.slope=x.form.constant%x.form.slope))

theorem census {gs : List Gate} (chosen : Chosen gs) : gs.all reading=true := by
  cases chosen <;> decide +kernel

theorem foot {gs : List Gate} (chosen : Chosen gs) {g : Gate} (mem : g∈gs) (t : ℕ)
    (one : value g.form t%576=82) : Row314FootRank.Foot (value g.form t) := by
  have good := List.all_eq_true.mp (census chosen) g mem
  simp only [reading,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at good
  obtain ⟨s,a⟩ | ⟨x,inside,ds,eq⟩ := good
  · have bad : value g.form t%576=g.form.constant%576 := by simp [value,Nat.add_mod,Nat.mul_mod,s]
    exact False.elim (a (bad.symm.trans one))
  · refine ⟨b81_28,CompanionBook.of81_28,x,inside,?_⟩
    simp only [value,Nat.add_mod,Nat.mul_mod,ds,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
    exact eq

theorem seed {gs : List Gate} (chosen : Chosen gs) {g : Gate} (mem : g∈gs) (t : ℕ)
    (one : value g.form t%576=82) : Row314RebookedFootprints.Seed (value g.form t) :=
  Or.inr (Or.inl ⟨one,foot chosen mem t one,gs,chosen,g,mem,t,rfl⟩)

theorem shield {R : ℕ → Prop} {f : Form} {gs : List Gate} (book : Row314CarrySix.Book f gs)
    (chosen : Chosen gs) {g : Gate} (mem : g∈gs) (t : ℕ) (cheap : R (value f t))
    (one : value g.form t%576=82) : Row314CarrySixShield.Shield R (value g.form t) :=
  .seed (.seed (seed chosen mem t one)) (Or.inr ⟨value f t,cheap,f,gs,book,g,mem,t,rfl,rfl⟩)

#print axioms census
#print axioms foot
#print axioms seed
#print axioms shield
end CollatzConjecture.Row314WideSixOldSeed
