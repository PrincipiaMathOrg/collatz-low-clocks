import Collatz.Community.Ledger.Row314Cell28FloorCover

namespace CollatzConjecture.Row314Cell28FloorFrontier
open ThreeHeightSixGateCertificates (value)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314LocalizedFootprints (LowDonors)
open Row314TariffBottom (parent)
open TwoHelperCatalog (B D)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option maxRecDepth 40000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 2048

def index (t : ℕ) := 66150148095846055+1752976676930715648*t

theorem parent_index (t : ℕ) : parent (index t)=B 4 t := by
  change 82+288*(66150148095846055+1752976676930715648*t) =
    19051242651603663922+504857282956046106624*t
  omega

/-- The first intermediate label itself buys the original caller as gate zero of book 729/220. -/
theorem called (t : ℕ) : Row314FootCallerCheap.Called (B 4 t) := by
  let k := 2018742312494+53496602689536*t
  let gs := Row314JointCheap.book729_220
  have d : value ⟨546706,419904⟩ k=D 4 t := by
    change 546706+419904*k=847677971986027282+22463437455746924544*t
    dsimp [k]; omega
  have sd : Shield (D 4 t) :=
    (TwoHelperCatalogCarry.donor_shields (R:=CheapSix) (fun _ h => Or.inl h) 4 t).1
  refine ⟨_,gs,.of729_220,gs[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),k,?_,?_⟩
  · rw [d]
    exact Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset sd)
  change 19051242651603663922+504857282956046106624*t=12287026+9437184*k
  dsimp [k]; omega

theorem floor (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (B 4 t) := Or.inl (Or.inl (called t))

theorem kept (L t : ℕ) : Row314BuyerFootprints.Kept L (B 4 t) :=
  ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl (floor t)),
    fun raised => raised.2.2.2.1 (floor t)⟩

theorem unchecked (t : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Checked (index t) := by
  have odd : index t%2=1 := by unfold index; omega
  rintro (cheap|splice|inside|⟨v,eq,direct|virt⟩)
  · have := cheap_even cheap; omega
  · have := splice_even splice; omega
  · have := interior_even inside; omega
  · unfold index at eq
    rcases direct with first|second
    · cases first <;> omega
    · cases second <;> omega
  · unfold index at eq
    cases virt <;> omega

/-- The entire fourth catalog row satisfies the explicit frontier guards on the Buyer rank. -/
theorem explicit (L t : ℕ) : Row314BuyerFootprints.Explicit L (index t) := by
  refine ⟨Or.inr ⟨by unfold index; omega,(parent_index t) ▸ kept L t⟩,?_,?_,unchecked t⟩
  · unfold index; omega
  · rintro ⟨u,e⟩
    unfold index at e
    rcases e with e|e|e|e|e|e <;> omega

theorem covered_explicit {h : ℕ} (hit : Row314Cell28FloorCover.Covered h) (L : ℕ) :
    Row314BuyerFootprints.Explicit L h := by
  obtain ⟨c,_,z,eq⟩ := hit
  have e : parent h=B 4 (c.param z) := by
    rw [eq]
    unfold Row314Cell28FloorCover.Cover.param Row314Cell28FloorCover.Cover.b B value
    dsimp
    ring
  have p := parent_index (c.param z)
  rw [←p] at e
  have hidx : h=index (c.param z) := by unfold parent at e; omega
  exact hidx ▸ explicit L _

#print axioms called
#print axioms explicit
#print axioms covered_explicit
end CollatzConjecture.Row314Cell28FloorFrontier
