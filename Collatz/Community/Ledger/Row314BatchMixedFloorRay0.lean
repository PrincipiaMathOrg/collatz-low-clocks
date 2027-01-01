import Collatz.Community.Ledger.Row314BatchMixedFloorBudget
import Collatz.Community.Ledger.Row314BatchMixedFloorContacts

namespace CollatzConjecture.Row314BatchMixedFloorRay0

open Row314BatchMixedFloorBudget (B C E)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option exponentiation.threshold 60000
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The two anchored Floor helpers and all intervening dyadic steps fit a
    unit-priced height-one caller, throughout this physical Shield progression. -/
theorem covered (q : ℕ) (hq : 0<q) : Row314BatchMixedPrice.Covered (B q) := by
  obtain ⟨cp,cm,ep,em,costC,costE,budget⟩ := Row314BatchMixedFloorBudget.budgets q hq
  obtain ⟨left,right,lo,hi⟩ := Row314BatchMixedFloorContacts.contacts q hq
  exact ⟨C q,E q,q,34117,47996,cp,cm,ep,em,hq,costC,costE,budget,left,right,lo,hi⟩

theorem pay {extra P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (q : ℕ) (hq : 0<q) :
    Below (Row314BatchShieldCrossed.cost extra) P (B q) → Q P (B q) :=
  Row314BatchMixedPrice.pay inv (Row314BatchMixedFloorBudget.residue q hq) (covered q hq)

theorem original_pay {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (q : ℕ) (hq : 0<q) :
    Below Row314BatchPointed.weight P (B q) → Q P (B q) := pay inv q hq

theorem successor_pay {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (q : ℕ) (hq : 0<q) :
    Below Row314CrossedFloorBatchCriterion.weight P (B q) → Q P (B q) := pay inv q hq

#print axioms covered
#print axioms pay
#print axioms original_pay
#print axioms successor_pay
end CollatzConjecture.Row314BatchMixedFloorRay0
