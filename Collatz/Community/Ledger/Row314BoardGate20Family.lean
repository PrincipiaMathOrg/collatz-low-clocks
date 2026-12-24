import Collatz.Community.Ledger.Row314BoardAxisMark
import Collatz.Community.Ledger.Row314BoardAxisGate
import Collatz.Community.Ledger.Row314BoardOriginalRemaining
import Collatz.Community.Ledger.Row314OwnerFloorDiscount
import Collatz.Community.Ledger.Row314Gate20Assembly

namespace CollatzConjecture.Row314BoardGate20Family

open Row314CrossedFloorBatchCriterion (weight)
open Row314CommonRank (Below)
open Row314CertifiedBudgetRank (Supports)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BoardOriginalRemaining (Family)
open ThreeLowPairRank (Q)

/-- The full raw buyer, at its own original price, for every natural cofactor. -/
theorem supports20 (j : ℕ) : Supports weight (204762898+603979776*j) (weight (204762898+603979776*j)) := by
  by_cases sh : Shield (204762898+603979776*j)
  · obtain ⟨t,eqn⟩ := Row314BoardAxisGate.gate20 j sh
    rw [eqn] at sh ⊢
    exact Row314Gate20Assembly.supports t sh
  · intro P inv below
    have own : Row314OwnTwoLift.OwnOne (204762898+603979776*j) := by
      change _ % 576 = 82 ∧ _ % 147456 ≠ 65170
      omega
    have clear (extra : ℕ → Prop) : ¬Row314NestedSiblingRule.Mark extra (204762898+603979776*j) := by
      have eqn : 82+576*(355491+1048576*j) = 204762898+603979776*j := by omega
      exact eqn ▸ Row314BoardAxisMark.unmarked20 j extra
    exact Row314OwnerFloorDiscount.unmarked_unshielded inv own sh (clear _) below

theorem pay20 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : Below weight P (204762898+603979776*j)) : Q P (204762898+603979776*j) :=
  supports20 j P inv below

theorem family20 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) : Family P 19 := by
  intro j _ _ _ _ below
  change Below weight P (82+288*(2*(355491+1048576*j))) at below
  change Q P (82+288*(2*(355491+1048576*j)))
  have eqn : 82+288*(2*(355491+1048576*j)) = 204762898+603979776*j := by omega
  rw [eqn] at below ⊢
  exact pay20 inv j below

end CollatzConjecture.Row314BoardGate20Family
