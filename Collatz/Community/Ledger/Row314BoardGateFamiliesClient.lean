import Collatz.Community.Ledger.Row314BoardGateFamilies

namespace CollatzConjecture.Row314BoardGateFamiliesClient
open Row314CommonRank (Below)
open Row314CrossedFloorBatchCriterion (weight)
open ThreeLowPairRank (Q)

theorem original_prices {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    (Below weight P (1714712338+4831838208*j) → Q P (1714712338+4831838208*j)) ∧
    (Below weight P (8962469650+9663676416*j) → Q P (8962469650+9663676416*j)) :=
  ⟨Row314BoardGateFamilies.pay23 inv j,Row314BoardGateFamilies.pay24 inv j⟩

theorem both_families {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314BoardOriginalRemaining.Family P 22 ∧ Row314BoardOriginalRemaining.Family P 23 :=
  ⟨Row314BoardGateFamilies.family23 inv,Row314BoardGateFamilies.family24 inv⟩

end CollatzConjecture.Row314BoardGateFamiliesClient
