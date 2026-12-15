import Collatz.Community.Ledger.Row314BoardAxisMark
import Collatz.Community.Ledger.Row314BoardAxisGate
import Collatz.Community.Ledger.Row314BoardOriginalRemaining
import Collatz.Community.Ledger.Row314OwnerFloorDiscount
import Collatz.Community.Ledger.GateK23Closed
import Collatz.Community.Ledger.GateK24Closed

namespace CollatzConjecture.Row314BoardGateFamilies

open Row314CrossedFloorBatchCriterion (weight)
open Row314CommonRank (Below)
open Row314CertifiedBudgetRank (Supports)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BoardOriginalRemaining (Family)
open ThreeLowPairRank (Q)

/-- The full raw buyer, at its own original price, for every natural cofactor. -/
theorem supports23 (j : ℕ) : Supports weight (1714712338+4831838208*j) (weight (1714712338+4831838208*j)) := by
  by_cases sh : Shield (1714712338+4831838208*j)
  · obtain ⟨t,eqn⟩ := Row314BoardAxisGate.gate23 j sh
    rw [eqn] at sh ⊢
    exact GateK23Closed.supports t sh
  · intro P inv below
    have own : Row314OwnTwoLift.OwnOne (1714712338+4831838208*j) := by
      change _ % 576 = 82 ∧ _ % 147456 ≠ 65170
      omega
    have clear (extra : ℕ → Prop) : ¬Row314NestedSiblingRule.Mark extra (1714712338+4831838208*j) := by
      have eqn : 82+576*(2976931+8388608*j) = 1714712338+4831838208*j := by omega
      exact eqn ▸ Row314BoardAxisMark.unmarked23 j extra
    exact Row314OwnerFloorDiscount.unmarked_unshielded inv own sh (clear _) below

theorem pay23 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : Below weight P (1714712338+4831838208*j)) : Q P (1714712338+4831838208*j) :=
  supports23 j P inv below

theorem family23 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) : Family P 22 := by
  intro j _ _ _ _ below
  change Below weight P (82+288*(2*(2976931+8388608*j))) at below
  change Q P (82+288*(2*(2976931+8388608*j)))
  have eqn : 82+288*(2*(2976931+8388608*j)) = 1714712338+4831838208*j := by omega
  rw [eqn] at below ⊢
  exact pay23 inv j below

/-- The full raw buyer, at its own original price, for every natural cofactor. -/
theorem supports24 (j : ℕ) : Supports weight (8962469650+9663676416*j) (weight (8962469650+9663676416*j)) := by
  by_cases sh : Shield (8962469650+9663676416*j)
  · obtain ⟨t,eqn⟩ := Row314BoardAxisGate.gate24 j sh
    rw [eqn] at sh ⊢
    exact GateK24Closed.supports t sh
  · intro P inv below
    have own : Row314OwnTwoLift.OwnOne (8962469650+9663676416*j) := by
      change _ % 576 = 82 ∧ _ % 147456 ≠ 65170
      omega
    have clear (extra : ℕ → Prop) : ¬Row314NestedSiblingRule.Mark extra (8962469650+9663676416*j) := by
      have eqn : 82+576*(15559843+16777216*j) = 8962469650+9663676416*j := by omega
      exact eqn ▸ Row314BoardAxisMark.unmarked24 j extra
    exact Row314OwnerFloorDiscount.unmarked_unshielded inv own sh (clear _) below

theorem pay24 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : Below weight P (8962469650+9663676416*j)) : Q P (8962469650+9663676416*j) :=
  supports24 j P inv below

theorem family24 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) : Family P 23 := by
  intro j _ _ _ _ below
  change Below weight P (82+288*(2*(15559843+16777216*j))) at below
  change Q P (82+288*(2*(15559843+16777216*j)))
  have eqn : 82+288*(2*(15559843+16777216*j)) = 8962469650+9663676416*j := by omega
  rw [eqn] at below ⊢
  exact pay24 inv j below

#print axioms supports23
#print axioms pay23
#print axioms family23
#print axioms supports24
#print axioms pay24
#print axioms family24
end CollatzConjecture.Row314BoardGateFamilies
