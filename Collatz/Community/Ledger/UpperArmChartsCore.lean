import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Thirteen upper-arm depth-16 buyer charts: arithmetic core.
   Part lean-cc34bb2e77bb.  NativeUpperProfileSource geometry,
   spend/support discharge, Supported identification and
   dyadic receipt identification are explicit hypotheses;
   this file proves the chart-count/depth/cost arithmetic. -/

namespace UpperArmChartsCore

/-- Depth-16 dyadic chart size. -/
theorem depth16_size : 2 ^ 16 = 65536 := by decide

/-- Thirteen charts at depth 16. -/
theorem chart_total : 13 * 65536 = 851968 := by decide

/-- Case split: discharging each of thirteen cases covers
    the whole set of cases. -/
theorem case_cover {done total : Nat} (h : done = 13) (ht : total = 13) :
    done = total := by omega

/-- Original-cost transport: a cost bound at original H1
    price transports to any larger budget. -/
theorem cost_transport {cost budget budget' : Nat}
    (h : cost ≤ budget) (hb : budget ≤ budget') : cost ≤ budget' :=
  Nat.le_trans h hb

/-- Assembly with geometry, spend, Supported and receipt
    identification explicit. -/
theorem package
    (geometry spend supported receipts : Prop)
    (hg : geometry) (hs : spend) (hu : supported) (hr : receipts) :
    geometry ∧ spend ∧ supported ∧ receipts ∧ 2 ^ 16 = 65536 :=
  ⟨hg, hs, hu, hr, depth16_size⟩

end UpperArmChartsCore
