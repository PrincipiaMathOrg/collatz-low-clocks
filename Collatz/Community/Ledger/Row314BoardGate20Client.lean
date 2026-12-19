import Collatz.Community.Ledger.Row314BoardGate20Remaining

namespace CollatzConjecture.Row314BoardGate20Client
theorem raw_buyer (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P (204762898+603979776*j)) :
    ThreeLowPairRank.Q P (204762898+603979776*j) :=
  Row314BoardGate20Family.pay20 inv j below

theorem remaining_goals (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔ ∀ i : Fin 34,
      (i.val < 21 ∧ i.val ≠ 15 ∧ i.val ≠ 19) ∨ i.val = 28 → Row314BoardOriginalRemaining.Family P i :=
  Row314BoardGate20Remaining.remaining_iff inv
end CollatzConjecture.Row314BoardGate20Client
