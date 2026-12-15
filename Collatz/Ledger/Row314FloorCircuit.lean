import Collatz.Ledger.Row314DemandedFloorChains

namespace CollatzConjecture.Row314FloorCircuit

open AffineHelperChain (Chain)
open ThreeHeightSixGateCertificates (Form value)
open Row314TariffBottom (parent)
open Row314DemandedFloorChains (Covered Ticket)
open private live from Collatz.Community.Ledger.Row314Cell28FloorCover
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
open private off_cover from Collatz.Ledger.Row314DemandedFloorChains
open private not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

/-- Restrict the common parameter to positive odd values. -/
private def ray (c a b : ℕ) : Form :=
  let s := 2^a*3^b
  ⟨c+s,2*s⟩

/-- Six direct Floor progressions, with the most expensive one as the original caller. -/
def circuit : Chain :=
  ⟨ray 159251309362 317 29,316,
   [⟨ray 3593431470898 248 56,true,247,247⟩,
    ⟨ray 50456678194 207 62,false,206,122⟩,
    ⟨ray 159251309362 317 2,false,232,317⟩,
    ⟨ray 3593431470898 247 65,false,247,247⟩,
    ⟨ray 50456678194 206 98,true,206,201⟩],312⟩

def ix (t : ℕ) := 63625692847981752936545501828186759009807075009340556549749248366367826277845911654331906465795339588038687+127251385695963505873091003656373518019614150018681113099498496732735652555691823308663812931590678070165504*t

theorem parent_eq (t : ℕ) : parent (ix t)=value circuit.caller t := by
  change 82+288*ix t = 18324199540218744845725104526517786594824437602690080286327783529513933968019622556447589062149057801355141938+36648399080437489691450209053035573189648875205380160572655567059027867936039245112895178124298115284207665152*t
  unfold ix; omega

theorem covered (t : ℕ) : Covered (ix t) :=
  ⟨circuit,t,parent_eq t,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem pay {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (L t : ℕ) :
    Row314TariffBottom.Goal (Row314BuyerFootprints.weight L) P (ix t) :=
  Row314DemandedFloorChains.covered_pay inv (covered t)

private theorem ticket : Ticket circuit.caller := by decide +kernel

theorem floor (t : ℕ) : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (parent (ix t)) := by
  rw [parent_eq]
  exact Or.inl (Or.inr (Or.inr (Or.inl (Row314DemandedFloorChains.donor ticket t))))

theorem explicit (L t : ℕ) : Row314BuyerFootprints.Explicit L (ix t) := by
  have fl := floor t
  have keep : Row314BuyerFootprints.Kept L (parent (ix t)) :=
    ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (Or.inl fl),
     fun promoted => promoted.2.2.2.1 fl⟩
  refine ⟨Or.inr ⟨by unfold ix; omega,keep⟩,by unfold ix; omega,?_,?_⟩
  · rintro ⟨z,eq⟩; unfold ix at eq; rcases eq with q|q|q|q|q|q <;> omega
  have odd : ix t%2=1 := by unfold ix; omega
  rintro (cheap|splice|inside|⟨v,eq,direct|virt⟩)
  · have := cheap_even cheap; omega
  · have := splice_even splice; omega
  · have := interior_even inside; omega
  · unfold ix at eq; rcases direct with first|second
    · cases first <;> omega
    · cases second <;> omega
  · unfold ix at eq; cases virt <;> omega

private theorem separates (t : ℕ) : ∀ i : Fin 10, ∀ u, parent (ix t) ≠ TwoHelperCatalog.B i u := by
  have sep : ∀ i : Fin 10, RebookedCrossedCuts.separated 18324199540218744845725104526517786594824437602690080286327783529513933968019622556447589062149057801355141938 36648399080437489691450209053035573189648875205380160572655567059027867936039245112895178124298115284207665152
      (TwoHelperCatalog.baseB i) (TwoHelperCatalog.stepB i) := by decide +kernel
  intro i u eq
  apply TwoHelperLedgerCuts.different (sep i) t u
  exact (parent_eq t).symm.trans eq

theorem outside_earlier (t : ℕ) : ¬Row314H2Port.Replayed (ix t) ∧
    ¬Row314Cell28FloorCover.Covered (ix t) ∧ ¬Row314TwoDonorCuts.Cut (ix t) := by
  refine ⟨?_,off_cover (separates t),?_⟩
  · rintro ⟨k,e,_⟩; unfold ix at e; omega
  · rintro ⟨i,_,u,e⟩; exact separates t i u e

theorem outside_book (t : ℕ) (i : Fin 46) (u : ℕ) :
    parent (ix t) ≠ TwoHelperBook.B i u ∧ parent (ix t) ≠ TwoHelperBook.D i u ∧
    parent (ix t) ≠ TwoHelperBook.E i u := by
  have sep : ∀ j : Fin 46, let r := TwoHelperBook.row j
      let f := circuit.caller
      RebookedCrossedCuts.separated f.constant f.slope r.b r.bs ∧
      RebookedCrossedCuts.separated f.constant f.slope r.d r.ds ∧
      RebookedCrossedCuts.separated f.constant f.slope r.e r.es := by decide +kernel
  rw [parent_eq]
  exact ⟨TwoHelperLedgerCuts.different (sep i).1 t u,
    TwoHelperLedgerCuts.different (sep i).2.1 t u,TwoHelperLedgerCuts.different (sep i).2.2 t u⟩

theorem opposite : ¬OriginalPaidRayResidual.Merged (parent (ix 0)) := by
  apply not_merged_of_phases (s:=2021)
  exact Or.inr (by decide +kernel)

#print axioms covered
#print axioms pay
#print axioms explicit
#print axioms outside_earlier
#print axioms outside_book
#print axioms opposite
end CollatzConjecture.Row314FloorCircuit
