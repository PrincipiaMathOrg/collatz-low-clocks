import Collatz.Community.Ledger.Row314BoardOriginalMark
import Collatz.Community.Ledger.Row314BoardPrefixCoefficients

namespace CollatzConjecture.Row314BoardIssuerFullPrice

open Row314BoardPrefixRepresentatives (buyer markedIndex)
open Row314BoardMarkedOrigin (issuer stock)
open Row314CommonRank (Below)
open Row314CrossedFloorBatchCriterion (weight)
open ThreeLowPairRank (Q)
open Row314NestedSiblingRule (Mark)
open Row314TwoFamilyIndependentFootprints (Shield)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem own (j : ℕ) : Row314OwnTwoLift.OwnOne (buyer j) := by
  change (204762898+301989888*j)%576=82 ∧ (204762898+301989888*j)%147456 ≠ 65170
  omega

/-- The physical comparison at its original budget, without assuming a
callback at the buyer, for every cofactor whose issuer has been purchased. -/
theorem from_purchase {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (s : ℕ)
    (purchase : Row314PaidCrossed.PaidCrossed stock (issuer s) ∨ Row314BatchPointed.Extra (issuer s))
    (below : Below weight P (buyer (markedIndex s))) : Q P (buyer (markedIndex s)) := by
  have clear : ¬Mark Extra (buyer (markedIndex s)) := by
    intro marked
    obtain ⟨unpaid,outside⟩ := (Row314BoardOriginalMark.mark_iff s).mp marked
    exact purchase.elim unpaid outside
  exact Row314OwnerFloorDiscount.unmarked_unshielded inv (own _)
    (Row314BoardPrefixRepresentatives.marked_off_shield s) clear below

/-- Failure of both physical charge readings gives a genuine comparison under
the caller's own Below. This applies even without a source guard premise. -/
theorem from_two_readings {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (noMarked : ¬Row314BoardPrefixCoefficients.marked (buyer j))
    (noShield : ¬Row314BoardPrefixCoefficients.shield (buyer j))
    (below : Below weight P (buyer j)) : Q P (buyer j) := by
  have off : ¬Shield (buyer j) := fun sh =>
    noShield ((Row314BoardPrefixCoefficients.shield_iff j).mpr
      (Row314BoardPrefixRepresentatives.shield_index sh))
  have clear : ¬Mark Extra (buyer j) := fun hm =>
    noMarked ((Row314BoardPrefixCoefficients.marked_iff j).mpr
      (Row314BoardAxisMark.required_parameter j Extra hm))
  exact Row314OwnerFloorDiscount.unmarked_unshielded inv (own j) off clear below

#print axioms from_purchase
#print axioms from_two_readings
end CollatzConjecture.Row314BoardIssuerFullPrice
