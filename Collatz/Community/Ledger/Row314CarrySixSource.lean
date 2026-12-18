import Collatz.Community.Ledger.Row314RegisteredCarryCharts

namespace CollatzConjecture.Row314CarrySixSource
open ThreeHeightSixGateCertificates (value)
open Row314RegisteredCarryCharts (FootEntry)
open Row314DirectAffineCoupons (stock)
open Row314TwoFamilyIndependentFootprints (CheapSix)

/-- A booked Foot purchase can use any of the original inexpensive Six sources. -/
theorem funded (f : FootEntry) (t : ℕ)
    (low : CheapSix (value f.owner t)) (phase : value f.helper.form t % 576 = 82) :
    stock (value f.helper.form t) = 2^30 * value f.helper.form t := by
  obtain ⟨gs, reg, registered, other, mem⟩ := f.registered
  have edge : Row314CarrySix.Edge (value f.owner t) (value f.helper.form t) :=
    ⟨_, _, reg, f.helper, mem, t, rfl, rfl⟩
  apply Row314Shared54Coupons.carry_price phase
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨phase,gs,registered,other,_,mem,?_⟩
    simp [value,Nat.add_mod]
  · exact Or.inr ⟨_,low,edge⟩

theorem image (f : FootEntry) (t : ℕ)
    (source : Row314TwoFamilyLower.SixImages (value f.owner t))
    (phase : value f.helper.form t % 576 = 82) :
    stock (value f.helper.form t) = 2^30 * value f.helper.form t :=
  funded f t (Or.inr (Or.inr source)) phase

theorem previous (f : FootEntry) (t x : ℕ)
    (source : Row314CarrySix.Edge x (value f.owner t))
    (six : value f.owner t % 4608 = 946) (phase : value f.helper.form t % 576 = 82) :
    stock (value f.helper.form t) = 2^30 * value f.helper.form t :=
  funded f t (Or.inr (Or.inl ⟨six,x,source⟩)) phase

#print axioms funded
#print axioms image
#print axioms previous
end CollatzConjecture.Row314CarrySixSource
