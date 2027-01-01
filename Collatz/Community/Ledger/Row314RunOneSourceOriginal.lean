import Collatz.Community.Ledger.Row314RunOneSourceIssuerClosed
import Collatz.Community.Ledger.Row314RunOneSourceMarkedWitness
import Collatz.Community.Ledger.Row314RunOneTubeShield
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314OwnerFloorDiscount
import Collatz.Community.Ledger.Row314PaidCrossed

namespace CollatzConjecture.Row314RunOneSourceOriginal
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open Row314CommonRank (Below parent Paid)
open Row314NestedSiblingRule (Mark)
open ThreeLowPairRank (Q)

abbrev buyer (n : ℕ) := 82+576*(14923+2^14*n)
abbrev source := Row314RunOneSourceIssuerKeep.src
noncomputable abbrev stock := Row314CostedPointed.oldWeight Row314FootRank.high Row314TwoFamilyIndependentPointed.fee

/-- The arithmetic supplier may establish either original physical orientation. -/
abbrev FundedAt (j : ℕ) := ∀ {h t : ℕ}, parent h=source t → j=321148848+1162261467*t →
  Paid stock h ∨ Row314PaidCrossed.Crossed stock h

theorem outside (n : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (buyer n) := by
  exact Row314RunOneTubeShield.outside_tube n

theorem not_marked (n : ℕ) (pay : FundedAt n) : ¬Mark Extra (buyer n) := by
  intro mark
  have eqn : buyer n=Row314RunOneSourceMarkedWitness.buyer n := by
    unfold buyer Row314RunOneSourceMarkedWitness.buyer
    omega
  rw [eqn] at mark
  obtain ⟨h,_,res,_,_,t,at_source,source_index⟩ := Row314RunOneSourceMarkedWitness.required
    Row314RunOneSourceIssuerClosed.complete n Extra mark
  rcases pay at_source source_index with straight | crossed
  · exact res.2.2.2.1 straight
  · exact res.2.2.2.2 (Or.inr (Or.inr crossed))

theorem original (n : ℕ) (pay : FundedAt n) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below Row314CriticalOriginal.old P (buyer n)) : Q P (buyer n) := by
  have own : Row314OwnTwoLift.OwnOne (buyer n) := by
    unfold Row314OwnTwoLift.OwnOne buyer
    constructor <;> omega
  exact Row314OwnerFloorDiscount.unmarked_unshielded inv own (outside n) (not_marked n pay) below

#print axioms outside
#print axioms not_marked
#print axioms original
end CollatzConjecture.Row314RunOneSourceOriginal
