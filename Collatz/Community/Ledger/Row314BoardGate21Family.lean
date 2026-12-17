import Collatz.Community.Ledger.GateK21Closed
import Collatz.Community.Ledger.Row314BoardAxisGate
import Collatz.Community.Ledger.Row314BoardAxisMark
import Collatz.Community.Ledger.Row314BoardOriginalRemaining
import Collatz.Community.Ledger.Row314OwnerFloorDiscount

namespace CollatzConjecture.Row314BoardGate21Family
open Row314CrossedFloorBatchCriterion (weight)
open Row314CommonRank (Below)
open Row314CertifiedBudgetRank (Supports)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BoardOriginalRemaining (Family)
open ThreeLowPairRank (Q)

theorem supports21 (j : ℕ) : Supports weight (1110732562+1207959552*j) (weight (1110732562+1207959552*j)) := by
  by_cases sh : Shield (1110732562+1207959552*j)
  · obtain ⟨t,eqn⟩ := Row314BoardAxisGate.gate21 j sh
    rw [eqn] at sh ⊢
    exact GateK21Closed.supports t sh
  · intro P inv below
    have own : Row314OwnTwoLift.OwnOne (1110732562+1207959552*j) := by
      change _ % 576 = 82 ∧ _ % 147456 ≠ 65170
      omega
    have clear (extra : ℕ → Prop) : ¬Row314NestedSiblingRule.Mark extra (1110732562+1207959552*j) := by
      have eqn : 82+576*(1928355+2097152*j) = 1110732562+1207959552*j := by omega
      exact eqn ▸ Row314BoardAxisMark.unmarked21 j extra
    exact Row314OwnerFloorDiscount.unmarked_unshielded inv own sh (clear _) below

theorem pay21 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : Below weight P (1110732562+1207959552*j)) : Q P (1110732562+1207959552*j) :=
  supports21 j P inv below

theorem family21 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) : Family P 20 := by
  intro j _ _ _ _ below
  change Below weight P (82+288*(2*(1928355+2097152*j))) at below
  change Q P (82+288*(2*(1928355+2097152*j)))
  have eqn : 82+288*(2*(1928355+2097152*j)) = 1110732562+1207959552*j := by omega
  rw [eqn] at below ⊢
  exact pay21 inv j below

end CollatzConjecture.Row314BoardGate21Family
#print axioms CollatzConjecture.Row314BoardGate21Family.family21
