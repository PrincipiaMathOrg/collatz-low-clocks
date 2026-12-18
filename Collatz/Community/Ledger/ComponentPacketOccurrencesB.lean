import Collatz.Community.Ledger.ComponentPacketSourceRule
import Collatz.Community.Ledger.TriplingPaperPackedTable

/-! # Per-group counts of the 41 component-join omissions in the original table (groups 10-18)

Part lean-4b2b3034f18b. Kernel counts, per numeric group of
`TriplingPaperOccupancyCensus.original_numeric_rows`, of the rows erased by
`ComponentPacketSourceRule.catalog`. Consumed by `ComponentPacketOccurrences`.
-/

namespace CollatzConjecture.ComponentPacketOccurrences

open TriplingMersenneSupport TriplingOneFamilySparseRequests FullHorizonOccupancy
open TriplingPaperOccupancyCensus
open DirectedPrefixSourceRule (erased)

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
set_option Elab.async false

theorem count10 : (numericGroup10.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 0 := by
  decide +kernel

theorem count11 : (numericGroup11.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 3 := by
  decide +kernel

theorem count12 : (numericGroup12.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 0 := by
  decide +kernel

theorem count13 : (numericGroup13.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 1 := by
  decide +kernel

theorem count14 : (numericGroup14.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 4 := by
  decide +kernel

theorem count15 : (numericGroup15.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 1 := by
  decide +kernel

theorem count16 : (numericGroup16.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 3 := by
  decide +kernel

theorem count17 : (numericGroup17.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 2 := by
  decide +kernel

theorem count18 : (numericGroup18.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 0 := by
  decide +kernel

end CollatzConjecture.ComponentPacketOccurrences
