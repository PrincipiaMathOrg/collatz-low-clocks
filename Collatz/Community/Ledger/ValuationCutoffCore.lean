import Collatz.Community.Ledger.ValuationLayerCore

namespace ValuationCutoffCore

/-- Second staged slice, small-price mass
(lean-6a29cc2e5151): cutoff arithmetic. First
representative 287754848 lies below `3^19`; 214 explicit
tables split by ray bounds each side; valuation layer
below 19 is at most 18. Signed-port congruence,
identification and dyadic-prefix count unproved;
neither open step discharged, Collatz not proved. -/
theorem cutoff_lt : 287754848 < 3 ^ 19 := by norm_num

theorem table_split {a b : Nat} (h : a + b = 214) :
    a ≤ 214 ∧ b ≤ 214 := by omega

theorem layer_le {v : Nat} (h : v < 19) : v ≤ 18 := by omega

theorem package {a b v : Nat} (h : a + b = 214) (hv : v < 19) :
    287754848 < 3 ^ 19 ∧ a ≤ 214 ∧ v ≤ 18 :=
  ⟨cutoff_lt, (table_split h).1, layer_le hv⟩

end ValuationCutoffCore
