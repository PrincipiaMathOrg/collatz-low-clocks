import Collatz.Community.Ledger.Row314Exact62IssuerClosed
import Collatz.Community.Ledger.Row314Exact62MarkedWitness
import Collatz.Community.Ledger.Row314RunOneTubeShield
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314OwnerFloorDiscount
import Collatz.Community.Ledger.Row314Source4575Paid
import Collatz.Community.Ledger.Row314PaidCrossed

namespace CollatzConjecture.Row314Exact62Original
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open Row314CommonRank (Below parent Paid)
open Row314NestedSiblingRule (Mark)
open ThreeLowPairRank (Q)

abbrev buyer (n : ℕ) := 82+576*(17750879242396777035+2^64*n)
abbrev source := Row314Exact62IssuerKeep.src
noncomputable abbrev stock := Row314CostedPointed.oldWeight Row314FootRank.high Row314TwoFamilyIndependentPointed.fee

/-- The arithmetic supplier may establish either original physical orientation. -/
abbrev Funded := ∀ {h t : ℕ}, parent h=source t →
  Paid stock h ∨ Row314PaidCrossed.Crossed stock h

theorem source_stock (t : ℕ) : stock (source t)=2^65*source t := by
  have eq : source t=Row314Source4575Paid.source (1301396893+2147483648*t) := by
    unfold source Row314Exact62IssuerKeep.src Row314Source4575Paid.source
    omega
  rw [eq]
  exact Row314Source4575Paid.source_stock _

theorem outside (n : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (buyer n) := by
  have eq : buyer n=82+576*(14923+16384*(1083427688134568+1125899906842624*n)) := by
    unfold buyer
    ring
  rw [eq]
  exact Row314RunOneTubeShield.outside_tube _

theorem not_marked (pay : Funded) (n : ℕ) : ¬Mark Extra (buyer n) := by
  intro mark
  have eqn : buyer n=Row314Exact62MarkedWitness.buyer n := by
    unfold buyer Row314Exact62MarkedWitness.buyer
    omega
  rw [eqn] at mark
  obtain ⟨h,_,res,_,_,t,at_source⟩ := Row314Exact62MarkedWitness.required
    Row314Exact62IssuerClosed.complete n Extra mark
  rcases pay at_source with straight | crossed
  · exact res.2.2.2.1 straight
  · exact res.2.2.2.2 (Or.inr (Or.inr crossed))

theorem original (pay : Funded) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below Row314CriticalOriginal.old P (buyer n)) : Q P (buyer n) := by
  have own : Row314OwnTwoLift.OwnOne (buyer n) := by
    unfold Row314OwnTwoLift.OwnOne buyer
    constructor <;> omega
  exact Row314OwnerFloorDiscount.unmarked_unshielded inv own (outside n) (not_marked pay n) below

#print axioms outside
#print axioms source_stock
#print axioms not_marked
#print axioms original
end CollatzConjecture.Row314Exact62Original
