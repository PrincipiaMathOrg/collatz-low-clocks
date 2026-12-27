import Collatz.Community.Ledger.Row314BoardAxisMark
import Collatz.Community.Ledger.Row314BoardAxisGate
import Collatz.Community.Ledger.Row314BoardOriginalRemaining
import Collatz.Community.Ledger.Row314OwnerFloorDiscount
import Collatz.Community.Ledger.Row314Gate22Assembly

namespace CollatzConjecture.Row314BoardGate22Family

open Row314CrossedFloorBatchCriterion (weight)
open Row314CommonRank (Below)
open Row314CertifiedBudgetRank (Supports)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BoardOriginalRemaining (Family)
open ThreeLowPairRank (Q)

/-- The full raw buyer, at its own original price, for every natural cofactor. -/
theorem supports22 (j : ℕ) : Supports weight (506752786+2415919104*j) (weight (506752786+2415919104*j)) := by
  by_cases sh : Shield (506752786+2415919104*j)
  · obtain ⟨t,eqn⟩ := Row314BoardAxisGate.gate22 j sh
    rw [eqn] at sh ⊢
    exact Row314Gate22Assembly.supports t sh
  · intro P inv below
    have own : Row314OwnTwoLift.OwnOne (506752786+2415919104*j) := by
      change _ % 576 = 82 ∧ _ % 147456 ≠ 65170
      omega
    have clear (extra : ℕ → Prop) : ¬Row314NestedSiblingRule.Mark extra (506752786+2415919104*j) := by
      have eqn : 82+576*(879779+4194304*j) = 506752786+2415919104*j := by omega
      exact eqn ▸ Row314BoardAxisMark.unmarked22 j extra
    exact Row314OwnerFloorDiscount.unmarked_unshielded inv own sh (clear _) below

theorem pay22 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : Below weight P (506752786+2415919104*j)) : Q P (506752786+2415919104*j) :=
  supports22 j P inv below

theorem family22 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) : Family P 21 := by
  intro j _ _ _ _ below
  change Below weight P (82+288*(2*(879779+4194304*j))) at below
  change Q P (82+288*(2*(879779+4194304*j)))
  have eqn : 82+288*(2*(879779+4194304*j)) = 506752786+2415919104*j := by omega
  rw [eqn] at below ⊢
  exact pay22 inv j below

end CollatzConjecture.Row314BoardGate22Family
