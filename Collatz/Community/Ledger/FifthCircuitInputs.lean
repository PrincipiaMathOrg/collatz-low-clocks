import Collatz.Community.Ledger.FifthBuyerRank
import Collatz.Community.Ledger.FifthCarryFoot
import Collatz.Community.Ledger.TwoHelperCatalog
namespace CollatzConjecture.FifthCircuitInputs
open FifthCarryAxis (b d h)
open Row314SmallerTransfers (Meets)
open Row314BuyerFootprints (weight)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TariffBottom (parent)
open FifthUniversalPrice (W)
set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

theorem before_paid (L t : ℕ) : Row314BuyerFootprints.Explicit L (h t) := by
  obtain ⟨eq,even,special,_⟩:=FifthCarryAxis.source t
  exact ⟨Or.inl ⟨even,by change Shield (82+288*h t);rw [←eq];exact (FifthCarryWitnesses.shield t).1⟩,
    special,FifthCarryFoot.clear_six t,FifthCarryFoot.clear_checked t⟩

private theorem separate (i : Fin 10) : RebookedCrossedCuts.separated
    2468080437824737657782053074 17846465180606059534306246656 (TwoHelperCatalog.baseB i) (TwoHelperCatalog.stepB i) := by
  revert i;decide +kernel

theorem outside_catalog (i : Fin 10) (t v : ℕ) : b t≠TwoHelperCatalog.B i v := by
  intro same
  have off : (b t)%(TwoHelperCatalog.stepB i)≠(TwoHelperCatalog.baseB i)%(TwoHelperCatalog.stepB i) :=
    RebookedCrossedCuts.excludes (separate i) t
  apply off
  rw [same]
  exact Nat.add_mul_mod_self_left _ _ _

theorem linked (t : ℕ) : Meets (b t) (9*d t-1) ∧ Meets (9*b t-1) (d t) :=
  ⟨⟨42,0,FifthCarryAxis.lower t⟩,⟨42,0,FifthCarryAxis.upper t⟩⟩

/-- Any eligibility test containing the actual height-one donors and any link relation
containing crossed meetings fail the representative minimum on this family. -/
theorem below_representative (E : ℕ→Prop) (L t : ℕ) (eligible : ℕ→Prop) (link : ℕ→ℕ→Prop)
    (one : ∀ x,x%576=82→eligible x)
    (cross : ∀ x y,Meets x (9*y-1)→Meets (9*x-1) y→link x y) :
    ¬(∀ y,eligible y→link (b t) y→W E L (b t)≤W E L y) := by
  intro smallest
  exact (Nat.not_le_of_lt (FifthUniversalPrice.cheaper E L t))
    (smallest (d t) (one _ (FifthCarryAxis.edge_d t).2.2.2.2) (cross _ _ (linked t).1 (linked t).2))

/-- The two primitive purchase constructors suffice at an arbitrary buyer and at the named parent. -/
theorem available (E : ℕ→Prop) (L x t : ℕ) (A : ℕ→Prop)
    (smaller : ∀ y,0<y→y%9=1→W E L y<W E L x→A y)
    (cross : ∀ z y,Meets z (9*y-1)→Meets (9*z-1) y→A y→A z)
    (cap : W E L (d t)<W E L x) : A (b t) := by
  obtain ⟨_,_,_,_,_,pos,unit,_⟩:=FifthCarryAxis.source t
  exact cross _ _ (linked t).1 (linked t).2 (smaller _ pos unit cap)

theorem own_available (E : ℕ→Prop) (L t : ℕ) (A : ℕ→Prop)
    (smaller : ∀ y,0<y→y%9=1→W E L y<W E L (b t)→A y)
    (cross : ∀ z y,Meets z (9*y-1)→Meets (9*z-1) y→A y→A z) : A (b t) :=
  available E L (b t) t A smaller cross (FifthUniversalPrice.cheaper E L t)

#print axioms before_paid
#print axioms outside_catalog
#print axioms below_representative
#print axioms own_available
end CollatzConjecture.FifthCircuitInputs
