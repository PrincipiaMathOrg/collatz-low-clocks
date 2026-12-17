import Collatz.Community.Ledger.Row314BoardGate22Remaining

namespace CollatzConjecture.Row314BoardGate22Client
open Row314BoardOriginalRemaining (Family)
open Row314CrossedFloorBatchCriterion (Remaining weight)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

theorem original_buyer {P : ℕ → Prop} (hinv : ∀ n, P n ↔ P (shortcutStep n))
    (j : ℕ) (budget : Below weight P (506752786 + 2415919104*j)) :
    Q P (506752786 + 2415919104*j) :=
  Row314BoardGate22Remaining.original_price hinv j budget

theorem original_remaining {P : ℕ → Prop} (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ ∀ i : Fin 34, (i.val < 21 ∧ i.val ≠ 15) ∨ i.val = 28 → Family P i :=
  Row314BoardGate22Remaining.remaining_iff hinv

end CollatzConjecture.Row314BoardGate22Client
