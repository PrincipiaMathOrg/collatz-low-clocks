import Collatz.Ledger.PowerTwoFiftySixthBlock0
import Collatz.Ledger.PowerTwoFiftySixthBlock1
import Collatz.Ledger.PowerTwoFiftySixthBlock2
import Collatz.Ledger.PowerTwoFiftySixthBlock3
import Collatz.Ledger.PowerTwoFiftySixthBlock4
import Collatz.Ledger.PowerTwoFiftySixthBlock5
import Collatz.Ledger.PowerTwoFiftySixthBlock6
import Collatz.Ledger.PowerTwoFiftySixthBlock7
import Collatz.Ledger.PowerTwoFiftySixthBlock8
import Collatz.Ledger.PowerTwoFiftySixthBlock9
import Collatz.Ledger.PowerTwoFiftySixthBlock10
import Collatz.Ledger.PowerTwoFiftySixthBlock11
import Collatz.Ledger.PowerTwoFiftySixthBlock12
import Collatz.Ledger.PowerTwoFiftySixthBlock13
import Collatz.Ledger.PowerTwoFiftySixthBlock14
import Collatz.Ledger.PowerTwoFiftySixthBlock15
import Collatz.Ledger.PowerTwoFiftySixthBlock16
import Collatz.Ledger.PowerTwoFiftySixthBlock17
import Collatz.Ledger.PowerTwoFiftySixthBlock18
import Collatz.Ledger.PowerTwoFiftySixthBlock19
import Collatz.Ledger.PowerTwoFiftySixthBlock20
import Collatz.Ledger.PowerTwoFiftySixthBlock21
import Collatz.Ledger.PowerTwoFiftySixthBlock22
import Collatz.Ledger.PowerTwoFiftySixthBlock23
import Collatz.Ledger.PowerTwoFiftySixthBlock24
import Collatz.Ledger.PowerTwoFiftySixthBlock25
import Collatz.Ledger.PowerTwoFiftySixthBlock26
import Collatz.Ledger.PowerTwoFiftySixthBlock27
import Collatz.Ledger.PowerTwoFiftySixthBlock28
import Collatz.Ledger.PowerTwoFiftySixthBlock29
import Collatz.Ledger.PowerTwoFiftySixthBlock30
import Collatz.Ledger.PowerTwoFiftySixthBlock31
import Collatz.Ledger.PowerTwoFiftySixthBlock32
import Collatz.Ledger.PowerTwoFiftySixthBlock33
import Collatz.Ledger.PowerTwoFiftySixthBlock34
import Collatz.Ledger.PowerTwoFiftySixthBlock35
import Collatz.Ledger.PowerTwoFiftySixthBlock36
import Collatz.Ledger.PowerTwoFiftySixthBlock37
import Collatz.Ledger.PowerTwoFiftySixthBlock38
import Collatz.Ledger.PowerTwoFiftySixthBlock39
import Collatz.Ledger.PowerTwoFiftySixthBlock40
import Collatz.Ledger.PowerTwoFiftySixthBlock41
import Collatz.Ledger.PowerTwoFiftySixthBlock42
import Collatz.Ledger.PowerTwoFiftySixthBlock43
import Collatz.Ledger.PowerTwoFiftySixthBlock44
import Collatz.Ledger.PowerTwoFiftySixthBlock45
import Collatz.Ledger.PowerTwoFiftySixthBlock46
import Collatz.Ledger.PowerTwoFiftySixthBlock47
import Collatz.Ledger.PowerTwoFiftySixthBlock48
import Collatz.Ledger.PowerTwoFiftySixthBlock49
import Collatz.Ledger.PowerTwoFiftySixthBlock50
import Collatz.Ledger.PowerTwoFiftySixthBlock51
import Collatz.Ledger.PowerTwoFiftySixthBlock52
import Collatz.Ledger.PowerTwoFiftySixthBlock53
import Collatz.Ledger.PowerTwoFiftySixthBlock54
import Collatz.Ledger.PowerTwoFiftySixthBlock55
import Collatz.Ledger.PowerTwoFiftySixthBlock56
import Collatz.Ledger.PowerTwoFiftySixthBlock57
import Collatz.Ledger.PowerTwoFiftySixthBlock58
import Collatz.Ledger.PowerTwoFiftySixthBlock59
import Collatz.Ledger.PowerTwoFiftySixthBlock60
import Collatz.Ledger.PowerTwoFiftySixthBlock61
import Collatz.Ledger.PowerTwoFiftySixthBlock62
import Collatz.Ledger.PowerTwoFiftySixthBlock63
import Collatz.Ledger.PowerTwoFiftySixthBlock64
import Collatz.Ledger.PowerTwoFiftySixthBlock65
import Collatz.Ledger.PowerTwoFiftySixthBlock66
import Collatz.Ledger.PowerTwoFiftySixthBlock67
import Collatz.Ledger.PowerTwoFiftySixthBlock68
import Collatz.Ledger.PowerTwoFiftySixthBlock69
import Collatz.Ledger.PowerTwoFiftySixthBlock70
import Collatz.Ledger.PowerTwoFiftySixthBlock71
import Collatz.Ledger.PowerTwoFiftySixthBlock72
import Collatz.Ledger.PowerTwoFiftySixthBlock73
import Collatz.Ledger.PowerTwoFiftySixthBlock74
import Collatz.Ledger.PowerTwoFiftySixthBlock75
import Collatz.Ledger.PowerTwoFiftySixthBlock76
import Collatz.Ledger.PowerTwoFiftySixthBlock77
import Collatz.Ledger.PowerTwoFiftySixthBlock78
import Collatz.Ledger.PowerTwoFiftySixthBlock79
import Collatz.Ledger.PowerTwoFiftySixthBlock80

/-! Assemble the complete ternary cover in least-significant trit order. -/
namespace CollatzConjecture.PowerTwoFiftySixthTable
open PowerRayTable (Spec Sheet check fork)
open PowerHalfTable (Tree Comparison)
set_option maxHeartbeats 520000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 8192

def spec : Spec := ⟨14,147456,7570,2^84⟩

def table : Tree :=
  (.split
    (.split
      (.split (.split PowerTwoFiftySixthBlock0.table PowerTwoFiftySixthBlock27.table PowerTwoFiftySixthBlock54.table) (.split PowerTwoFiftySixthBlock9.table PowerTwoFiftySixthBlock36.table PowerTwoFiftySixthBlock63.table) (.split PowerTwoFiftySixthBlock18.table PowerTwoFiftySixthBlock45.table PowerTwoFiftySixthBlock72.table))
      (.split (.split PowerTwoFiftySixthBlock3.table PowerTwoFiftySixthBlock30.table PowerTwoFiftySixthBlock57.table) (.split PowerTwoFiftySixthBlock12.table PowerTwoFiftySixthBlock39.table PowerTwoFiftySixthBlock66.table) (.split PowerTwoFiftySixthBlock21.table PowerTwoFiftySixthBlock48.table PowerTwoFiftySixthBlock75.table))
      (.split (.split PowerTwoFiftySixthBlock6.table PowerTwoFiftySixthBlock33.table PowerTwoFiftySixthBlock60.table) (.split PowerTwoFiftySixthBlock15.table PowerTwoFiftySixthBlock42.table PowerTwoFiftySixthBlock69.table) (.split PowerTwoFiftySixthBlock24.table PowerTwoFiftySixthBlock51.table PowerTwoFiftySixthBlock78.table)))
    (.split
      (.split (.split PowerTwoFiftySixthBlock1.table PowerTwoFiftySixthBlock28.table PowerTwoFiftySixthBlock55.table) (.split PowerTwoFiftySixthBlock10.table PowerTwoFiftySixthBlock37.table PowerTwoFiftySixthBlock64.table) (.split PowerTwoFiftySixthBlock19.table PowerTwoFiftySixthBlock46.table PowerTwoFiftySixthBlock73.table))
      (.split (.split PowerTwoFiftySixthBlock4.table PowerTwoFiftySixthBlock31.table PowerTwoFiftySixthBlock58.table) (.split PowerTwoFiftySixthBlock13.table PowerTwoFiftySixthBlock40.table PowerTwoFiftySixthBlock67.table) (.split PowerTwoFiftySixthBlock22.table PowerTwoFiftySixthBlock49.table PowerTwoFiftySixthBlock76.table))
      (.split (.split PowerTwoFiftySixthBlock7.table PowerTwoFiftySixthBlock34.table PowerTwoFiftySixthBlock61.table) (.split PowerTwoFiftySixthBlock16.table PowerTwoFiftySixthBlock43.table PowerTwoFiftySixthBlock70.table) (.split PowerTwoFiftySixthBlock25.table PowerTwoFiftySixthBlock52.table PowerTwoFiftySixthBlock79.table)))
    (.split
      (.split (.split PowerTwoFiftySixthBlock2.table PowerTwoFiftySixthBlock29.table PowerTwoFiftySixthBlock56.table) (.split PowerTwoFiftySixthBlock11.table PowerTwoFiftySixthBlock38.table PowerTwoFiftySixthBlock65.table) (.split PowerTwoFiftySixthBlock20.table PowerTwoFiftySixthBlock47.table PowerTwoFiftySixthBlock74.table))
      (.split (.split PowerTwoFiftySixthBlock5.table PowerTwoFiftySixthBlock32.table PowerTwoFiftySixthBlock59.table) (.split PowerTwoFiftySixthBlock14.table PowerTwoFiftySixthBlock41.table PowerTwoFiftySixthBlock68.table) (.split PowerTwoFiftySixthBlock23.table PowerTwoFiftySixthBlock50.table PowerTwoFiftySixthBlock77.table))
      (.split (.split PowerTwoFiftySixthBlock8.table PowerTwoFiftySixthBlock35.table PowerTwoFiftySixthBlock62.table) (.split PowerTwoFiftySixthBlock17.table PowerTwoFiftySixthBlock44.table PowerTwoFiftySixthBlock71.table) (.split PowerTwoFiftySixthBlock26.table PowerTwoFiftySixthBlock53.table PowerTwoFiftySixthBlock80.table))))

theorem checked : check spec ⟨81298,147456⟩ table=true :=
  (fork (s:=spec) (f:=⟨81298,147456⟩)
    (fork (s:=spec) (f:=⟨81298,442368⟩)
      (fork (s:=spec) (f:=⟨81298,1327104⟩) (fork (s:=spec) (f:=⟨81298,3981312⟩) PowerTwoFiftySixthBlock0.checked PowerTwoFiftySixthBlock27.checked PowerTwoFiftySixthBlock54.checked) (fork (s:=spec) (f:=⟨1408402,3981312⟩) PowerTwoFiftySixthBlock9.checked PowerTwoFiftySixthBlock36.checked PowerTwoFiftySixthBlock63.checked) (fork (s:=spec) (f:=⟨2735506,3981312⟩) PowerTwoFiftySixthBlock18.checked PowerTwoFiftySixthBlock45.checked PowerTwoFiftySixthBlock72.checked))
      (fork (s:=spec) (f:=⟨523666,1327104⟩) (fork (s:=spec) (f:=⟨523666,3981312⟩) PowerTwoFiftySixthBlock3.checked PowerTwoFiftySixthBlock30.checked PowerTwoFiftySixthBlock57.checked) (fork (s:=spec) (f:=⟨1850770,3981312⟩) PowerTwoFiftySixthBlock12.checked PowerTwoFiftySixthBlock39.checked PowerTwoFiftySixthBlock66.checked) (fork (s:=spec) (f:=⟨3177874,3981312⟩) PowerTwoFiftySixthBlock21.checked PowerTwoFiftySixthBlock48.checked PowerTwoFiftySixthBlock75.checked))
      (fork (s:=spec) (f:=⟨966034,1327104⟩) (fork (s:=spec) (f:=⟨966034,3981312⟩) PowerTwoFiftySixthBlock6.checked PowerTwoFiftySixthBlock33.checked PowerTwoFiftySixthBlock60.checked) (fork (s:=spec) (f:=⟨2293138,3981312⟩) PowerTwoFiftySixthBlock15.checked PowerTwoFiftySixthBlock42.checked PowerTwoFiftySixthBlock69.checked) (fork (s:=spec) (f:=⟨3620242,3981312⟩) PowerTwoFiftySixthBlock24.checked PowerTwoFiftySixthBlock51.checked PowerTwoFiftySixthBlock78.checked)))
    (fork (s:=spec) (f:=⟨228754,442368⟩)
      (fork (s:=spec) (f:=⟨228754,1327104⟩) (fork (s:=spec) (f:=⟨228754,3981312⟩) PowerTwoFiftySixthBlock1.checked PowerTwoFiftySixthBlock28.checked PowerTwoFiftySixthBlock55.checked) (fork (s:=spec) (f:=⟨1555858,3981312⟩) PowerTwoFiftySixthBlock10.checked PowerTwoFiftySixthBlock37.checked PowerTwoFiftySixthBlock64.checked) (fork (s:=spec) (f:=⟨2882962,3981312⟩) PowerTwoFiftySixthBlock19.checked PowerTwoFiftySixthBlock46.checked PowerTwoFiftySixthBlock73.checked))
      (fork (s:=spec) (f:=⟨671122,1327104⟩) (fork (s:=spec) (f:=⟨671122,3981312⟩) PowerTwoFiftySixthBlock4.checked PowerTwoFiftySixthBlock31.checked PowerTwoFiftySixthBlock58.checked) (fork (s:=spec) (f:=⟨1998226,3981312⟩) PowerTwoFiftySixthBlock13.checked PowerTwoFiftySixthBlock40.checked PowerTwoFiftySixthBlock67.checked) (fork (s:=spec) (f:=⟨3325330,3981312⟩) PowerTwoFiftySixthBlock22.checked PowerTwoFiftySixthBlock49.checked PowerTwoFiftySixthBlock76.checked))
      (fork (s:=spec) (f:=⟨1113490,1327104⟩) (fork (s:=spec) (f:=⟨1113490,3981312⟩) PowerTwoFiftySixthBlock7.checked PowerTwoFiftySixthBlock34.checked PowerTwoFiftySixthBlock61.checked) (fork (s:=spec) (f:=⟨2440594,3981312⟩) PowerTwoFiftySixthBlock16.checked PowerTwoFiftySixthBlock43.checked PowerTwoFiftySixthBlock70.checked) (fork (s:=spec) (f:=⟨3767698,3981312⟩) PowerTwoFiftySixthBlock25.checked PowerTwoFiftySixthBlock52.checked PowerTwoFiftySixthBlock79.checked)))
    (fork (s:=spec) (f:=⟨376210,442368⟩)
      (fork (s:=spec) (f:=⟨376210,1327104⟩) (fork (s:=spec) (f:=⟨376210,3981312⟩) PowerTwoFiftySixthBlock2.checked PowerTwoFiftySixthBlock29.checked PowerTwoFiftySixthBlock56.checked) (fork (s:=spec) (f:=⟨1703314,3981312⟩) PowerTwoFiftySixthBlock11.checked PowerTwoFiftySixthBlock38.checked PowerTwoFiftySixthBlock65.checked) (fork (s:=spec) (f:=⟨3030418,3981312⟩) PowerTwoFiftySixthBlock20.checked PowerTwoFiftySixthBlock47.checked PowerTwoFiftySixthBlock74.checked))
      (fork (s:=spec) (f:=⟨818578,1327104⟩) (fork (s:=spec) (f:=⟨818578,3981312⟩) PowerTwoFiftySixthBlock5.checked PowerTwoFiftySixthBlock32.checked PowerTwoFiftySixthBlock59.checked) (fork (s:=spec) (f:=⟨2145682,3981312⟩) PowerTwoFiftySixthBlock14.checked PowerTwoFiftySixthBlock41.checked PowerTwoFiftySixthBlock68.checked) (fork (s:=spec) (f:=⟨3472786,3981312⟩) PowerTwoFiftySixthBlock23.checked PowerTwoFiftySixthBlock50.checked PowerTwoFiftySixthBlock77.checked))
      (fork (s:=spec) (f:=⟨1260946,1327104⟩) (fork (s:=spec) (f:=⟨1260946,3981312⟩) PowerTwoFiftySixthBlock8.checked PowerTwoFiftySixthBlock35.checked PowerTwoFiftySixthBlock62.checked) (fork (s:=spec) (f:=⟨2588050,3981312⟩) PowerTwoFiftySixthBlock17.checked PowerTwoFiftySixthBlock44.checked PowerTwoFiftySixthBlock71.checked) (fork (s:=spec) (f:=⟨3915154,3981312⟩) PowerTwoFiftySixthBlock26.checked PowerTwoFiftySixthBlock53.checked PowerTwoFiftySixthBlock80.checked))))

def sheet : Sheet := ⟨spec,81298,table,checked⟩

theorem at_call {v d : ℕ} (hit : sheet.Call v d) :
    d%147456=7570 ∧ d<2^84*v :=
  ⟨(sheet.at_call hit).1,(sheet.at_call hit).2.1⟩

theorem whole {P : ℕ → Prop} (n : ℕ) (inv : ∀ j, P j ↔ P (shortcutStep j))
    (all : ∀ d, sheet.Call (81298+147456*n) d → Comparison P d) :
    Comparison P (81298+147456*n) :=
  sheet.whole (show (81298+147456*n)%147456=81298 by omega) inv all

#print axioms checked
#print axioms at_call
#print axioms whole
end CollatzConjecture.PowerTwoFiftySixthTable
