import Collatz.Community.Ledger.ComponentPacketSourceRule
import Collatz.Community.Ledger.TriplingPaperPackedTable

/-! # Per-group counts of the 41 component-join omissions in the original table (groups 00-09)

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

theorem count_initial : initialRequests.countP (erased ComponentPacketSourceRule.catalog) = 0 := by
  decide +kernel

theorem count00 : (numericGroup00.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 1 := by
  decide +kernel

theorem count01 : (numericGroup01.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 1 := by
  decide +kernel

theorem count02 : (numericGroup02.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 0 := by
  decide +kernel

theorem count03 : (numericGroup03.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 0 := by
  decide +kernel

theorem count04 : (numericGroup04.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 3 := by
  decide +kernel

theorem count05 : (numericGroup05.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 1 := by
  decide +kernel

theorem count06 : (numericGroup06.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 19 := by
  decide +kernel

theorem count07 : (numericGroup07.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 0 := by
  decide +kernel

theorem count08 : (numericGroup08.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 2 := by
  decide +kernel

theorem count09 : (numericGroup09.flatMap (fun p => certifiedReader p.count p.start p.bits)).countP
    (erased ComponentPacketSourceRule.catalog) = 0 := by
  decide +kernel

end CollatzConjecture.ComponentPacketOccurrences
