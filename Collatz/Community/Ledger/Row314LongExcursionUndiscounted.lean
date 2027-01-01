import Collatz.Community.Ledger.Row314LongExcursionPaid
import Collatz.Community.Ledger.LongExcursionFloorPrice

/-!
# Long-excursion Floor cylinders leave the residual Source off the discount

Composes `Row314LongExcursionPaid` (literal two-arm contacts, `PaidCrossed` packaging) with
`LongExcursionFloorPrice.old_lane_lt` (strict original price `old (donor z) < old (buyer z)`
whenever the buyer is not `Row314CostedPointed.Discounted`). The only remaining hypothesis is
that the buyer `82 + 576 z` is not discounted.
-/

namespace CollatzConjecture.Row314LongExcursionUndiscounted
open Row314LongExcursionPaid (buyer donor z16 z32 z64 z128)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- The buyer `82 + 576 z` is not discounted at the original rank. -/
abbrev Undiscounted (z : ℕ) : Prop :=
  ¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra (buyer z)

/-- Any Floor-lane address with literal two-arm contacts and an undiscounted buyer is
`PaidCrossed` at the original price, hence outside the residual `Source`. -/
theorem not_source_of_meets (z : ℕ) (hB : Undiscounted z)
    (lo : Row314SmallerTransfers.Meets (buyer z) (donor z))
    (hi : Row314SmallerTransfers.Meets (9 * buyer z - 1) (9 * donor z - 1)) :
    ¬Row314ResidualBuyerRank.Source (2 * z) :=
  fun s => s.crossed (Row314LongExcursionPaid.paidCrossed_of_meets _ z
    (LongExcursionFloorPrice.old_lane_lt z hB) lo hi)

theorem height16_not_source (u : ℕ) (hB : Undiscounted (z16 u)) :
    ¬Row314ResidualBuyerRank.Source (2 * z16 u) :=
  Row314LongExcursionPaid.height16_not_source u (LongExcursionFloorPrice.old_lane_lt _ hB)

theorem height32_not_source (u : ℕ) (hB : Undiscounted (z32 u)) :
    ¬Row314ResidualBuyerRank.Source (2 * z32 u) :=
  Row314LongExcursionPaid.height32_not_source u (LongExcursionFloorPrice.old_lane_lt _ hB)

theorem height64_not_source (u : ℕ) (hB : Undiscounted (z64 u)) :
    ¬Row314ResidualBuyerRank.Source (2 * z64 u) :=
  Row314LongExcursionPaid.height64_not_source u (LongExcursionFloorPrice.old_lane_lt _ hB)

theorem height128_not_source (u : ℕ) (hB : Undiscounted (z128 u)) :
    ¬Row314ResidualBuyerRank.Source (2 * z128 u) :=
  Row314LongExcursionPaid.height128_not_source u (LongExcursionFloorPrice.old_lane_lt _ hB)

end CollatzConjecture.Row314LongExcursionUndiscounted
