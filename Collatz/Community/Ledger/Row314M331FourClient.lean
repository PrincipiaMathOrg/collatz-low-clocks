import Collatz.Community.Ledger.Row314M331FourClasses

namespace CollatzConjecture.Row314M331FourClient
open Row314M331FourSeals (Seal)
open Row314M331FourClasses (Source modulus)
open Row314M331PairedWords (words)
open Row314M331MiddleDonor (stock issuer)
open Row314CommonRank (Paid)

private theorem address755945618 : Source .h755945618 [] 3871238996435486553 :=
  ⟨143379222090203205,268881450151595,by decide +kernel,34723394300253371137934,by decide +kernel,
    by change 818266040+3^19*34723394300253371137934 = 194237919602738+2^48*143379222090203205; decide +kernel⟩

private theorem address57725074 : Source .h57725074 [] 113328908087232213 :=
  ⟨4197366966193785,212527594349906,by decide +kernel,1016512895420177134023,by decide +kernel,
    by change 62483957+3^19*1016512895420177134023 = 194237919602738+2^48*4197366966193785; decide +kernel⟩

private theorem address726167698 : Source .h726167698 [] 93269142784161837 :=
  ⟨3454412695709697,174909181404431,by decide +kernel,836585192472772195038,by decide +kernel,
    by change 786033224+3^19*836585192472772195038 = 194237919602738+2^48*3454412695709697; decide +kernel⟩

private theorem address733823122 : Source .h733823122 [] 402367854764929320 :=
  ⟨14902513139441826,251522386359710,by decide +kernel,3609071330293558806081,by decide +kernel,
    by change 794319767+3^19*3609071330293558806081 = 194237919602738+2^48*14902513139441826; decide +kernel⟩

/-- The original owner cannot issue a residual on any accepted class. -/
theorem no_issuer (z : Seal) (xs : List (ℕ×ℕ)) (ok : ∀ w ∈ xs, w ∈ words)
    (F Keep Extra : ℕ → Prop) :
    ∃ r < modulus z xs, ∀ s, s % modulus z xs = r →
      ¬Row314CostedPointed.Residual Row314FootRank.high Row314TwoFamilyIndependentPointed.fee
        F Keep Extra (issuer s) := by
  obtain ⟨r,hr,all⟩ := Row314M331FourClasses.exact_class z xs ok
  exact ⟨r,hr,fun s hs residual => residual.2.2.2.1 (Row314M331FourClasses.priced ok ((all s).2 hs))⟩

#print axioms Row314M331FourSeals.shield
#print axioms Row314M331FourSeals.actual_stock
#print axioms Row314M331FourClasses.disjoint
#print axioms Row314M331FourClasses.exact_class
#print axioms Row314M331FourClasses.priced
#print axioms no_issuer

end CollatzConjecture.Row314M331FourClient
