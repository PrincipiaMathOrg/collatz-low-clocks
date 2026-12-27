import Collatz.Community.Ledger.Row314UnshieldedThreeCore

namespace CollatzConjecture.Row314Receiver24361
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314UnshieldedThree (pairs entire entire_at)
open Row314BoardB16IssuerTest (apart miss)
open Row314ShieldTrees (select mem onRay_iff)
open private directTable from Collatz.Community.Ledger.Row314ShieldNamedInputs
set_option maxRecDepth 120000
set_option maxHeartbeats 200000000

def receiver : Form := ⟨14032018,75497472⟩
abbrev buyer (j : ℕ) := value receiver j

theorem carry_contacts {s : Form} {gs : List Gate} (book : Row314CarrySix.Book s gs)
    {g : Gate} (mg : g∈gs) (t j : ℕ) (eqn : value g.form t=buyer j) : (s,g.form)∈pairs := by
  let A := fun v : Form × List Gate => v.2.all (fun g => apart g.form receiver || decide ((v.1,g.form)∈pairs))
  have cert : entire A Row314ShieldCarryBooks.charts=true := by decide +kernel
  have pay := List.all_eq_true.mp (entire_at (A:=A) (t:=Row314ShieldCarryBooks.charts) (x:=(s,gs)) cert (Row314ShieldCarryBooks.listed book)) g mg
  obtain drop|matched := Bool.or_eq_true_iff.mp pay
  · exact (miss drop t j eqn).elim
  · exact of_decide_eq_true matched

theorem no_direct (j : ℕ) : Row314ShieldNamedInputs.direct (buyer j)≠true := by
  have cert : entire (fun g => apart g receiver) directTable=true := by decide +kernel
  intro h
  obtain ⟨g,m,app⟩ := (select _ _).mp h
  obtain ⟨k,eq⟩ := (onRay_iff _ _).mp app
  exact miss (entire_at (A:=fun g : Form => apart g receiver) (t:=directTable) (x:=g) cert m) k j eq.symm

theorem no_transition (j a : ℕ) : ¬Row314ConditionalInterior.Transition a (buyer j) := by
  intro h
  have x := (Row314InteriorNoTwo.classify h).2.2
  change (7*(14032018+75497472*j)+2)%128=64 at x
  omega

#print axioms carry_contacts
#print axioms no_direct
#print axioms no_transition

end CollatzConjecture.Row314Receiver24361
