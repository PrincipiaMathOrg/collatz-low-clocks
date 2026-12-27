/- Unconditional Remaining slice-exclusion composition.

   The conditional composition in RemainingSliceExclusion assumed
   supports_all certificates for the R=73 mod512 and R=969 mod1024
   ray-40 families.  Both bridges have now landed:
   R73ForestCatalogueBridge (CollatzConjecture.R73ForestBridge.supports_all)
   and R969SupportsBridge
   (CollatzConjecture.R969SupportsBridge.supports_all), using
   kelvinleung's component/helper-pool method.  Their buyer forms are
   definitionally the explicit affine forms in the conditional
   hypotheses.  This file only instantiates those landed theorems;
   it is assembly plumbing, not a new mechanism.

   Slice/whole accounting: Remaining is reduced exactly to OffSlices,
   i.e. Source indices outside the H2 t=11721 mod32768 slice, the
   R73 t=73 mod512 slice, and the R969 t=969 mod1024 slice.  The
   surviving obligation still includes even-t ray 40, odd t outside
   that union, and off-ray parents.  Neither Row314 callback is
   discharged and Collatz is not proved. -/
import Collatz.Community.Ledger.RemainingSliceExclusion
import Collatz.Community.Ledger.R73ForestCatalogueBridge
import Collatz.Community.Ledger.R969SupportsBridge

namespace CollatzConjecture.RemainingSliceComposition

open Row314ResidualBuyerRank (Live)

/-- The R73 slice contains no Live index, unconditionally. -/
theorem not_live_h73_all (z : ℕ) :
    ¬Live (Row314CommonRank.parent
      (RemainingSliceExclusion.h73 z)) :=
  RemainingSliceExclusion.not_live_h73
    (fun z => R73ForestBridge.supports_all z) z

/-- The R969 slice contains no Live index, unconditionally. -/
theorem not_live_h969_all (z : ℕ) :
    ¬Live (Row314CommonRank.parent
      (RemainingSliceExclusion.h969 z)) :=
  RemainingSliceExclusion.not_live_h969
    (fun z => R969SupportsBridge.supports_all z) z

/-- Unconditional slice exclusion: Remaining is exactly the
off-slices obligation.  Even-t ray 40, odd t outside the
H2/R73/R969 union, and off-ray parents remain. -/
theorem remaining_iff_offSlices_all (P : ℕ → Prop) :
    Row314Ray40ThreeGates.Remaining P ↔
      RemainingSliceExclusion.OffSlices P :=
  RemainingSliceExclusion.remaining_iff_offSlices
    (fun z => R73ForestBridge.supports_all z)
    (fun z => R969SupportsBridge.supports_all z)
    P

/-- Forward form for downstream composition. -/
theorem remaining_of_offSlices_all {P : ℕ → Prop}
    (off : RemainingSliceExclusion.OffSlices P) :
    Row314Ray40ThreeGates.Remaining P :=
  (remaining_iff_offSlices_all P).mpr off

#print axioms not_live_h73_all
#print axioms not_live_h969_all
#print axioms remaining_iff_offSlices_all
#print axioms remaining_of_offSlices_all

end CollatzConjecture.RemainingSliceComposition
