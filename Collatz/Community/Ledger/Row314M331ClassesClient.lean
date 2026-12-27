import Collatz.Community.Ledger.Row314M331ExactClasses
import Collatz.Community.Ledger.Row314M331WordDisjoint

namespace CollatzConjecture.Row314M331ClassesClient
open Row314M331PaidClasses (Address)
open Row314M331MiddleDonor (issuer stock)
open Row314M331PairedWords (words)
open Row314CommonRank (Paid)

theorem seed (s : ℕ) : Address [] s ↔ s % 3^37 = 402367854764929320 := by
  have first : Address [] 402367854764929320 :=
    ⟨14902513139441826, 251522386359710, by decide +kernel, 3609071330293558806081, by decide +kernel, by change 794319767+3^19*3609071330293558806081 = 194237919602738+2^48*14902513139441826; decide +kernel⟩
  obtain ⟨r,_,hr⟩ := Row314M331ExactClasses.exact_class [] (by simp)
  change ∀ t, Address [] t ↔ t%3^37=r at hr
  have er := (hr _).1 first
  rw [show 402367854764929320 % 3^37 = 402367854764929320 by decide +kernel] at er
  simpa [←er] using (hr s)

theorem certified (xs : List (ℕ×ℕ)) (allow : ∀ w ∈ xs, w ∈ words) :
    ∃ r < 3^(19*xs.length+37), ∀ s, s % (3^(19*xs.length+37)) = r →
      Paid stock (issuer s) := by
  obtain ⟨r,hr,h⟩ := Row314M331ExactClasses.exact_class xs allow
  exact ⟨r,hr,fun s hs => Row314M331PaidClasses.pays allow ((h s).2 hs)⟩

theorem without_issuer (F Keep Extra : ℕ → Prop) (xs : List (ℕ×ℕ)) (allow : ∀ w ∈ xs, w ∈ words) :
    ∃ r < 3^(19*xs.length+37), ∀ s, s % (3^(19*xs.length+37)) = r →
      ¬Row314CostedPointed.Residual Row314FootRank.high Row314TwoFamilyIndependentPointed.fee
        F Keep Extra (issuer s) := by
  obtain ⟨r,hr,all⟩ := certified xs allow
  exact ⟨r,hr,fun s hs residual => residual.2.2.2.1 (all s hs)⟩

#print axioms Row314M331TritDispatch.select
#print axioms Row314M331TritDispatch.carry_class
#print axioms Row314M331PaidClasses.full_class
#print axioms Row314M331WordDisjoint.address_unique
#print axioms Row314M331ExactClasses.exact_class
#print axioms seed
#print axioms certified
#print axioms without_issuer

end CollatzConjecture.Row314M331ClassesClient
