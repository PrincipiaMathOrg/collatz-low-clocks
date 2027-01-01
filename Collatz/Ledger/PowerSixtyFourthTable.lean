import Collatz.Ledger.PowerSixtyFourthBlock0
import Collatz.Ledger.PowerSixtyFourthBlock1
import Collatz.Ledger.PowerSixtyFourthBlock2
import Collatz.Ledger.PowerSixtyFourthBlock3
import Collatz.Ledger.PowerSixtyFourthBlock4
import Collatz.Ledger.PowerSixtyFourthBlock5
import Collatz.Ledger.PowerSixtyFourthBlock6
import Collatz.Ledger.PowerSixtyFourthBlock7
import Collatz.Ledger.PowerSixtyFourthBlock8

/-! Assemble the complete ternary cover in least-significant trit order. -/
namespace CollatzConjecture.PowerSixtyFourthTable
open PowerRayTable (Spec Sheet check fork)
open PowerHalfTable (Tree Comparison)
set_option maxHeartbeats 520000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 8192

def spec : Spec := ⟨12,36864,7570,2^88⟩

def table : Tree :=
  (.split
    (.split
      PowerSixtyFourthBlock0.table
      PowerSixtyFourthBlock3.table
      PowerSixtyFourthBlock6.table)
    (.split
      PowerSixtyFourthBlock1.table
      PowerSixtyFourthBlock4.table
      PowerSixtyFourthBlock7.table)
    (.split
      PowerSixtyFourthBlock2.table
      PowerSixtyFourthBlock5.table
      PowerSixtyFourthBlock8.table))

theorem checked : check spec ⟨26002,36864⟩ table=true :=
  (fork (s:=spec) (f:=⟨26002,36864⟩)
    (fork (s:=spec) (f:=⟨26002,110592⟩)
      PowerSixtyFourthBlock0.checked
      PowerSixtyFourthBlock3.checked
      PowerSixtyFourthBlock6.checked)
    (fork (s:=spec) (f:=⟨62866,110592⟩)
      PowerSixtyFourthBlock1.checked
      PowerSixtyFourthBlock4.checked
      PowerSixtyFourthBlock7.checked)
    (fork (s:=spec) (f:=⟨99730,110592⟩)
      PowerSixtyFourthBlock2.checked
      PowerSixtyFourthBlock5.checked
      PowerSixtyFourthBlock8.checked))

def sheet : Sheet := ⟨spec,26002,table,checked⟩

theorem at_call {v d : ℕ} (hit : sheet.Call v d) :
    d%36864=7570 ∧ d<2^88*v :=
  ⟨(sheet.at_call hit).1,(sheet.at_call hit).2.1⟩

theorem whole {P : ℕ → Prop} (n : ℕ) (inv : ∀ j, P j ↔ P (shortcutStep j))
    (all : ∀ d, sheet.Call (26002+36864*n) d → Comparison P d) :
    Comparison P (26002+36864*n) :=
  sheet.whole (show (26002+36864*n)%36864=26002 by omega) inv all

#print axioms checked
#print axioms at_call
#print axioms whole
end CollatzConjecture.PowerSixtyFourthTable
