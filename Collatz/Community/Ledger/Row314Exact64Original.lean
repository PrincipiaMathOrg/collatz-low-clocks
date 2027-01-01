import Collatz.Community.Ledger.Row314Exact64Purchase
import Collatz.Community.Ledger.Row314Exact64IssuerClosed
import Collatz.Community.Ledger.Row314Exact64MarkedWitness
import Collatz.Community.Ledger.Row314RunOneTubeShield
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314OwnerFloorDiscount

namespace CollatzConjecture.Row314Exact64Original
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open Row314CommonRank (Below)
open Row314NestedSiblingRule (Mark)
open ThreeLowPairRank (Q)

abbrev buyer (n : ℕ) := 82+576*(26974251279251552843+2^66*n)

theorem not_marked (n : ℕ) : ¬ Mark Extra (buyer n) := by
  intro mark
  have eqn : buyer n=Row314Exact64MarkedWitness.buyer n := by
    unfold buyer Row314Exact64MarkedWitness.buyer
    omega
  rw [eqn] at mark
  obtain ⟨h,_,res,_,_,t,source⟩ := Row314Exact64MarkedWitness.required
    Row314Exact64IssuerClosed.complete n Extra mark
  rcases Row314Exact64Purchase.funded (t:=t) source with paid | crossed
  · exact res.2.2.2.1 paid
  · exact res.2.2.2.2 (Or.inr (Or.inr crossed))

/-- Every natural cofactor of the original (1,64) callback. -/
theorem original (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below Row314CriticalOriginal.old P (buyer n)) : Q P (buyer n) := by
  have own : Row314OwnTwoLift.OwnOne (buyer n) := by
    unfold Row314OwnTwoLift.OwnOne buyer
    constructor <;> omega
  exact Row314OwnerFloorDiscount.unmarked_unshielded inv own
    (Row314RunOneTubeShield.outside64 n) (not_marked n) below

#print axioms not_marked
#print axioms original
end CollatzConjecture.Row314Exact64Original
