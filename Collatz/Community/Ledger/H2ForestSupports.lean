-- Unconditional Supports on the 69-leaf odd-t h=2 chart, in the
-- H2Forest names of part lean-07341076766a. The mathematical content
-- is kelvinleung's landed RayOddChartWallet.support (same 69 leaves,
-- RayOddChartFull; see findings n-21d2e19736): this file only
-- identifies H2Forest.B with RayOddChartWallet.b and transports the
-- statement. It does not reprove the forest checker (H2ForestData /
-- Leaves / Assembly, by ryansandford) and does not need the hfloor
-- receipt hypothesis of H2ForestBridge.supports_of_floor for this
-- chart. No callback is discharged by this file alone: composing
-- Supports into Row314Ray40ThreeGates.Remaining at
-- Row314ResidualBuyerRank.rank via pay_if_original / Source
-- exclusion is separate, and the rest of Remaining stays open.
import Collatz.Community.Ledger.H2ForestData
import Collatz.Community.Ledger.RayOddChartWallet
import Collatz.Community.Ledger.Row314CertifiedBudgetRank
import Collatz.Community.Ledger.Row314PrepaidFrontier

namespace CollatzConjecture.H2ForestSupports

open Row314CertifiedBudgetRank (Supports)
open Row314PrepaidFrontier (old)

/-- The H2Forest chart parent is the RayOddChartWallet buyer:
    both are `247744033201614610 + 692533995824480256 * z`. -/
theorem B_eq_b (z : Nat) : H2Forest.B z = RayOddChartWallet.b z := by
  rw [H2Forest.B_eq z]
  change 247744033201614610 + 692533995824480256 * z =
    247744033201614610 + 692533995824480256 * z
  ring

/-- Main theorem: Supports at the old rank on the whole odd-t h=2
    chart, with no receipt hypothesis. `old` is an abbrev for
    `Row314CrossedFloorBatchCriterion.weight`, the weight in
    `RayOddChartWallet.support`, and `Supports old x (old x)` unfolds
    to the `Below weight` statement proved there. -/
theorem supports_all (z : Nat) :
    Supports old (H2Forest.B z) (old (H2Forest.B z)) := by
  intro P inv below
  rw [B_eq_b z] at below
  rw [B_eq_b z]
  exact RayOddChartWallet.support z P inv below

#print axioms B_eq_b
#print axioms supports_all

end CollatzConjecture.H2ForestSupports
