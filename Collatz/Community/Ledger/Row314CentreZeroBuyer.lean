import Collatz.Community.Ledger.Row314CentreZeroConcrete
import Collatz.Community.Ledger.Row314MiddleRaise

namespace CollatzConjecture.Row314CentreZeroBuyer

open Row314CommonRank (Below Frontier Guard Paid parent)
open Row314CentreZeroConcrete (Compatible Covered stock_compatible frontier_iff)
open Row314LocalizedFootprints (LowDonors)
open ThreeLowPairRank (Q)

/-- Middle promotion preserves the orders for every allowed set. In particular,
the Buyer tariff is this statement with `E := Row314BuyerFootprints.Allowed L`. -/
theorem promoted_compatible (E : ℕ → Prop) (L : ℕ) : Compatible (Row314MiddleRaise.weight E L) := by
  constructor
  · intro h even
    exact ((stock_compatible L).caller h even).trans (Row314MiddleRaise.weight_le E L _)
  · intro c hit comp good live
    have floor : Row314StratifiedPrice.Floor LowDonors c := Or.inl (Or.inr (Or.inl hit))
    exact (Row314MiddleRaise.weight_eq (fun p => p.2.2.2.1 floor) L).trans
      ((stock_compatible L).receiver c hit comp good live)

theorem promoted_frontier_iff (E : ℕ → Prop) (L : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Frontier (Row314MiddleRaise.weight E L) P ↔
      ∀ h, ¬ Covered h → Guard h → ¬ Paid (Row314MiddleRaise.weight E L) h →
        Below (Row314MiddleRaise.weight E L) P (parent h) → Q P (parent h) :=
  frontier_iff (promoted_compatible E L) inv

#print axioms promoted_frontier_iff

end CollatzConjecture.Row314CentreZeroBuyer
