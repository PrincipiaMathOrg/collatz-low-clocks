import Collatz.Community.Ledger.Row314CarrySixSource

namespace CollatzConjecture.Row314CarrySixTransition
open ThreeHeightSixGateCertificates (value)
open Row314RegisteredCarryCharts (FootEntry)
open Row314DirectAffineCoupons (stock)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)

/-- The certificate for a genuine Carry caller supplies the Shield proposition
needed by the next actual Interior purchase. -/
theorem seed (f : FootEntry) (t : ℕ) (cheap : CheapSix (value f.owner t))
    (phase : value f.helper.form t % 576 = 82) : Shield (value f.helper.form t) := by
  obtain ⟨gs,reg,book,other,mem⟩ := f.registered
  have edge : Row314CarrySix.Edge (value f.owner t) (value f.helper.form t) :=
    ⟨_,_,reg,f.helper,mem,t,rfl,rfl⟩
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    exact Or.inl ⟨phase,gs,book,other,_,mem,by simp [value,Nat.add_mod]⟩
  · exact Or.inr ⟨_,cheap,edge⟩

/-- An original source at the upper parent rate licenses its next registered
Interior receiver for every natural cofactor accepted by the transition. -/
theorem next_price {b c : ℕ} (on : Shield b) (original : Row314ConditionalInterior.Transition b c) :
    stock c = 2^30*c :=
  Row314Shared54Coupons.carry_price original.1 (.next on original)

theorem from_book (f : FootEntry) (t c : ℕ) (cheap : CheapSix (value f.owner t))
    (phase : value f.helper.form t % 576 = 82)
    (edge : Row314ConditionalInterior.Transition (value f.helper.form t) c) : stock c = 2^30*c :=
  next_price (seed f t cheap phase) edge

#print axioms seed
#print axioms next_price
#print axioms from_book
end CollatzConjecture.Row314CarrySixTransition
