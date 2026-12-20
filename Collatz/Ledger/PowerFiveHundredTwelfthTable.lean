import Collatz.Ledger.PowerFiveHundredTwelfthBlock0
import Collatz.Ledger.PowerFiveHundredTwelfthBlock1
import Collatz.Ledger.PowerFiveHundredTwelfthBlock2
import Collatz.Ledger.PowerFiveHundredTwelfthBlock3
import Collatz.Ledger.PowerFiveHundredTwelfthBlock4
import Collatz.Ledger.PowerFiveHundredTwelfthBlock5
import Collatz.Ledger.PowerFiveHundredTwelfthBlock6
import Collatz.Ledger.PowerFiveHundredTwelfthBlock7
import Collatz.Ledger.PowerFiveHundredTwelfthBlock8
import Collatz.Ledger.PowerFiveHundredTwelfthBlock9
import Collatz.Ledger.PowerFiveHundredTwelfthBlock10
import Collatz.Ledger.PowerFiveHundredTwelfthBlock11
import Collatz.Ledger.PowerFiveHundredTwelfthBlock12
import Collatz.Ledger.PowerFiveHundredTwelfthBlock13
import Collatz.Ledger.PowerFiveHundredTwelfthBlock14
import Collatz.Ledger.PowerFiveHundredTwelfthBlock15
import Collatz.Ledger.PowerFiveHundredTwelfthBlock16
import Collatz.Ledger.PowerFiveHundredTwelfthBlock17
import Collatz.Ledger.PowerFiveHundredTwelfthBlock18
import Collatz.Ledger.PowerFiveHundredTwelfthBlock19
import Collatz.Ledger.PowerFiveHundredTwelfthBlock20
import Collatz.Ledger.PowerFiveHundredTwelfthBlock21
import Collatz.Ledger.PowerFiveHundredTwelfthBlock22
import Collatz.Ledger.PowerFiveHundredTwelfthBlock23
import Collatz.Ledger.PowerFiveHundredTwelfthBlock24
import Collatz.Ledger.PowerFiveHundredTwelfthBlock25
import Collatz.Ledger.PowerFiveHundredTwelfthBlock26
import Collatz.Ledger.PowerFiveHundredTwelfthBlock27
import Collatz.Ledger.PowerFiveHundredTwelfthBlock28
import Collatz.Ledger.PowerFiveHundredTwelfthBlock29
import Collatz.Ledger.PowerFiveHundredTwelfthBlock30
import Collatz.Ledger.PowerFiveHundredTwelfthBlock31
import Collatz.Ledger.PowerFiveHundredTwelfthBlock32
import Collatz.Ledger.PowerFiveHundredTwelfthBlock33
import Collatz.Ledger.PowerFiveHundredTwelfthBlock34
import Collatz.Ledger.PowerFiveHundredTwelfthBlock35
import Collatz.Ledger.PowerFiveHundredTwelfthBlock36
import Collatz.Ledger.PowerFiveHundredTwelfthBlock37
import Collatz.Ledger.PowerFiveHundredTwelfthBlock38
import Collatz.Ledger.PowerFiveHundredTwelfthBlock39
import Collatz.Ledger.PowerFiveHundredTwelfthBlock40
import Collatz.Ledger.PowerFiveHundredTwelfthBlock41
import Collatz.Ledger.PowerFiveHundredTwelfthBlock42
import Collatz.Ledger.PowerFiveHundredTwelfthBlock43
import Collatz.Ledger.PowerFiveHundredTwelfthBlock44
import Collatz.Ledger.PowerFiveHundredTwelfthBlock45
import Collatz.Ledger.PowerFiveHundredTwelfthBlock46
import Collatz.Ledger.PowerFiveHundredTwelfthBlock47
import Collatz.Ledger.PowerFiveHundredTwelfthBlock48
import Collatz.Ledger.PowerFiveHundredTwelfthBlock49
import Collatz.Ledger.PowerFiveHundredTwelfthBlock50
import Collatz.Ledger.PowerFiveHundredTwelfthBlock51
import Collatz.Ledger.PowerFiveHundredTwelfthBlock52
import Collatz.Ledger.PowerFiveHundredTwelfthBlock53
import Collatz.Ledger.PowerFiveHundredTwelfthBlock54
import Collatz.Ledger.PowerFiveHundredTwelfthBlock55
import Collatz.Ledger.PowerFiveHundredTwelfthBlock56
import Collatz.Ledger.PowerFiveHundredTwelfthBlock57
import Collatz.Ledger.PowerFiveHundredTwelfthBlock58
import Collatz.Ledger.PowerFiveHundredTwelfthBlock59
import Collatz.Ledger.PowerFiveHundredTwelfthBlock60
import Collatz.Ledger.PowerFiveHundredTwelfthBlock61
import Collatz.Ledger.PowerFiveHundredTwelfthBlock62
import Collatz.Ledger.PowerFiveHundredTwelfthBlock63
import Collatz.Ledger.PowerFiveHundredTwelfthBlock64
import Collatz.Ledger.PowerFiveHundredTwelfthBlock65
import Collatz.Ledger.PowerFiveHundredTwelfthBlock66
import Collatz.Ledger.PowerFiveHundredTwelfthBlock67
import Collatz.Ledger.PowerFiveHundredTwelfthBlock68
import Collatz.Ledger.PowerFiveHundredTwelfthBlock69
import Collatz.Ledger.PowerFiveHundredTwelfthBlock70
import Collatz.Ledger.PowerFiveHundredTwelfthBlock71
import Collatz.Ledger.PowerFiveHundredTwelfthBlock72
import Collatz.Ledger.PowerFiveHundredTwelfthBlock73
import Collatz.Ledger.PowerFiveHundredTwelfthBlock74
import Collatz.Ledger.PowerFiveHundredTwelfthBlock75
import Collatz.Ledger.PowerFiveHundredTwelfthBlock76
import Collatz.Ledger.PowerFiveHundredTwelfthBlock77
import Collatz.Ledger.PowerFiveHundredTwelfthBlock78
import Collatz.Ledger.PowerFiveHundredTwelfthBlock79
import Collatz.Ledger.PowerFiveHundredTwelfthBlock80

/-! Assemble the complete ternary cover in least-significant trit order. -/
namespace CollatzConjecture.PowerFiveHundredTwelfthTable
open PowerRayTable (Spec Sheet check fork)
open PowerHalfTable (Tree Comparison)
set_option maxHeartbeats 520000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 8192

def spec : Spec := ⟨15,294912,7570,2^81⟩

def table : Tree :=
  (.split
    (.split
      (.split (.split PowerFiveHundredTwelfthBlock0.table PowerFiveHundredTwelfthBlock27.table PowerFiveHundredTwelfthBlock54.table) (.split PowerFiveHundredTwelfthBlock9.table PowerFiveHundredTwelfthBlock36.table PowerFiveHundredTwelfthBlock63.table) (.split PowerFiveHundredTwelfthBlock18.table PowerFiveHundredTwelfthBlock45.table PowerFiveHundredTwelfthBlock72.table))
      (.split (.split PowerFiveHundredTwelfthBlock3.table PowerFiveHundredTwelfthBlock30.table PowerFiveHundredTwelfthBlock57.table) (.split PowerFiveHundredTwelfthBlock12.table PowerFiveHundredTwelfthBlock39.table PowerFiveHundredTwelfthBlock66.table) (.split PowerFiveHundredTwelfthBlock21.table PowerFiveHundredTwelfthBlock48.table PowerFiveHundredTwelfthBlock75.table))
      (.split (.split PowerFiveHundredTwelfthBlock6.table PowerFiveHundredTwelfthBlock33.table PowerFiveHundredTwelfthBlock60.table) (.split PowerFiveHundredTwelfthBlock15.table PowerFiveHundredTwelfthBlock42.table PowerFiveHundredTwelfthBlock69.table) (.split PowerFiveHundredTwelfthBlock24.table PowerFiveHundredTwelfthBlock51.table PowerFiveHundredTwelfthBlock78.table)))
    (.split
      (.split (.split PowerFiveHundredTwelfthBlock1.table PowerFiveHundredTwelfthBlock28.table PowerFiveHundredTwelfthBlock55.table) (.split PowerFiveHundredTwelfthBlock10.table PowerFiveHundredTwelfthBlock37.table PowerFiveHundredTwelfthBlock64.table) (.split PowerFiveHundredTwelfthBlock19.table PowerFiveHundredTwelfthBlock46.table PowerFiveHundredTwelfthBlock73.table))
      (.split (.split PowerFiveHundredTwelfthBlock4.table PowerFiveHundredTwelfthBlock31.table PowerFiveHundredTwelfthBlock58.table) (.split PowerFiveHundredTwelfthBlock13.table PowerFiveHundredTwelfthBlock40.table PowerFiveHundredTwelfthBlock67.table) (.split PowerFiveHundredTwelfthBlock22.table PowerFiveHundredTwelfthBlock49.table PowerFiveHundredTwelfthBlock76.table))
      (.split (.split PowerFiveHundredTwelfthBlock7.table PowerFiveHundredTwelfthBlock34.table PowerFiveHundredTwelfthBlock61.table) (.split PowerFiveHundredTwelfthBlock16.table PowerFiveHundredTwelfthBlock43.table PowerFiveHundredTwelfthBlock70.table) (.split PowerFiveHundredTwelfthBlock25.table PowerFiveHundredTwelfthBlock52.table PowerFiveHundredTwelfthBlock79.table)))
    (.split
      (.split (.split PowerFiveHundredTwelfthBlock2.table PowerFiveHundredTwelfthBlock29.table PowerFiveHundredTwelfthBlock56.table) (.split PowerFiveHundredTwelfthBlock11.table PowerFiveHundredTwelfthBlock38.table PowerFiveHundredTwelfthBlock65.table) (.split PowerFiveHundredTwelfthBlock20.table PowerFiveHundredTwelfthBlock47.table PowerFiveHundredTwelfthBlock74.table))
      (.split (.split PowerFiveHundredTwelfthBlock5.table PowerFiveHundredTwelfthBlock32.table PowerFiveHundredTwelfthBlock59.table) (.split PowerFiveHundredTwelfthBlock14.table PowerFiveHundredTwelfthBlock41.table PowerFiveHundredTwelfthBlock68.table) (.split PowerFiveHundredTwelfthBlock23.table PowerFiveHundredTwelfthBlock50.table PowerFiveHundredTwelfthBlock77.table))
      (.split (.split PowerFiveHundredTwelfthBlock8.table PowerFiveHundredTwelfthBlock35.table PowerFiveHundredTwelfthBlock62.table) (.split PowerFiveHundredTwelfthBlock17.table PowerFiveHundredTwelfthBlock44.table PowerFiveHundredTwelfthBlock71.table) (.split PowerFiveHundredTwelfthBlock26.table PowerFiveHundredTwelfthBlock53.table PowerFiveHundredTwelfthBlock80.table))))

theorem checked : check spec ⟨155026,294912⟩ table=true :=
  (fork (s:=spec) (f:=⟨155026,294912⟩)
    (fork (s:=spec) (f:=⟨155026,884736⟩)
      (fork (s:=spec) (f:=⟨155026,2654208⟩) (fork (s:=spec) (f:=⟨155026,7962624⟩) PowerFiveHundredTwelfthBlock0.checked PowerFiveHundredTwelfthBlock27.checked PowerFiveHundredTwelfthBlock54.checked) (fork (s:=spec) (f:=⟨2809234,7962624⟩) PowerFiveHundredTwelfthBlock9.checked PowerFiveHundredTwelfthBlock36.checked PowerFiveHundredTwelfthBlock63.checked) (fork (s:=spec) (f:=⟨5463442,7962624⟩) PowerFiveHundredTwelfthBlock18.checked PowerFiveHundredTwelfthBlock45.checked PowerFiveHundredTwelfthBlock72.checked))
      (fork (s:=spec) (f:=⟨1039762,2654208⟩) (fork (s:=spec) (f:=⟨1039762,7962624⟩) PowerFiveHundredTwelfthBlock3.checked PowerFiveHundredTwelfthBlock30.checked PowerFiveHundredTwelfthBlock57.checked) (fork (s:=spec) (f:=⟨3693970,7962624⟩) PowerFiveHundredTwelfthBlock12.checked PowerFiveHundredTwelfthBlock39.checked PowerFiveHundredTwelfthBlock66.checked) (fork (s:=spec) (f:=⟨6348178,7962624⟩) PowerFiveHundredTwelfthBlock21.checked PowerFiveHundredTwelfthBlock48.checked PowerFiveHundredTwelfthBlock75.checked))
      (fork (s:=spec) (f:=⟨1924498,2654208⟩) (fork (s:=spec) (f:=⟨1924498,7962624⟩) PowerFiveHundredTwelfthBlock6.checked PowerFiveHundredTwelfthBlock33.checked PowerFiveHundredTwelfthBlock60.checked) (fork (s:=spec) (f:=⟨4578706,7962624⟩) PowerFiveHundredTwelfthBlock15.checked PowerFiveHundredTwelfthBlock42.checked PowerFiveHundredTwelfthBlock69.checked) (fork (s:=spec) (f:=⟨7232914,7962624⟩) PowerFiveHundredTwelfthBlock24.checked PowerFiveHundredTwelfthBlock51.checked PowerFiveHundredTwelfthBlock78.checked)))
    (fork (s:=spec) (f:=⟨449938,884736⟩)
      (fork (s:=spec) (f:=⟨449938,2654208⟩) (fork (s:=spec) (f:=⟨449938,7962624⟩) PowerFiveHundredTwelfthBlock1.checked PowerFiveHundredTwelfthBlock28.checked PowerFiveHundredTwelfthBlock55.checked) (fork (s:=spec) (f:=⟨3104146,7962624⟩) PowerFiveHundredTwelfthBlock10.checked PowerFiveHundredTwelfthBlock37.checked PowerFiveHundredTwelfthBlock64.checked) (fork (s:=spec) (f:=⟨5758354,7962624⟩) PowerFiveHundredTwelfthBlock19.checked PowerFiveHundredTwelfthBlock46.checked PowerFiveHundredTwelfthBlock73.checked))
      (fork (s:=spec) (f:=⟨1334674,2654208⟩) (fork (s:=spec) (f:=⟨1334674,7962624⟩) PowerFiveHundredTwelfthBlock4.checked PowerFiveHundredTwelfthBlock31.checked PowerFiveHundredTwelfthBlock58.checked) (fork (s:=spec) (f:=⟨3988882,7962624⟩) PowerFiveHundredTwelfthBlock13.checked PowerFiveHundredTwelfthBlock40.checked PowerFiveHundredTwelfthBlock67.checked) (fork (s:=spec) (f:=⟨6643090,7962624⟩) PowerFiveHundredTwelfthBlock22.checked PowerFiveHundredTwelfthBlock49.checked PowerFiveHundredTwelfthBlock76.checked))
      (fork (s:=spec) (f:=⟨2219410,2654208⟩) (fork (s:=spec) (f:=⟨2219410,7962624⟩) PowerFiveHundredTwelfthBlock7.checked PowerFiveHundredTwelfthBlock34.checked PowerFiveHundredTwelfthBlock61.checked) (fork (s:=spec) (f:=⟨4873618,7962624⟩) PowerFiveHundredTwelfthBlock16.checked PowerFiveHundredTwelfthBlock43.checked PowerFiveHundredTwelfthBlock70.checked) (fork (s:=spec) (f:=⟨7527826,7962624⟩) PowerFiveHundredTwelfthBlock25.checked PowerFiveHundredTwelfthBlock52.checked PowerFiveHundredTwelfthBlock79.checked)))
    (fork (s:=spec) (f:=⟨744850,884736⟩)
      (fork (s:=spec) (f:=⟨744850,2654208⟩) (fork (s:=spec) (f:=⟨744850,7962624⟩) PowerFiveHundredTwelfthBlock2.checked PowerFiveHundredTwelfthBlock29.checked PowerFiveHundredTwelfthBlock56.checked) (fork (s:=spec) (f:=⟨3399058,7962624⟩) PowerFiveHundredTwelfthBlock11.checked PowerFiveHundredTwelfthBlock38.checked PowerFiveHundredTwelfthBlock65.checked) (fork (s:=spec) (f:=⟨6053266,7962624⟩) PowerFiveHundredTwelfthBlock20.checked PowerFiveHundredTwelfthBlock47.checked PowerFiveHundredTwelfthBlock74.checked))
      (fork (s:=spec) (f:=⟨1629586,2654208⟩) (fork (s:=spec) (f:=⟨1629586,7962624⟩) PowerFiveHundredTwelfthBlock5.checked PowerFiveHundredTwelfthBlock32.checked PowerFiveHundredTwelfthBlock59.checked) (fork (s:=spec) (f:=⟨4283794,7962624⟩) PowerFiveHundredTwelfthBlock14.checked PowerFiveHundredTwelfthBlock41.checked PowerFiveHundredTwelfthBlock68.checked) (fork (s:=spec) (f:=⟨6938002,7962624⟩) PowerFiveHundredTwelfthBlock23.checked PowerFiveHundredTwelfthBlock50.checked PowerFiveHundredTwelfthBlock77.checked))
      (fork (s:=spec) (f:=⟨2514322,2654208⟩) (fork (s:=spec) (f:=⟨2514322,7962624⟩) PowerFiveHundredTwelfthBlock8.checked PowerFiveHundredTwelfthBlock35.checked PowerFiveHundredTwelfthBlock62.checked) (fork (s:=spec) (f:=⟨5168530,7962624⟩) PowerFiveHundredTwelfthBlock17.checked PowerFiveHundredTwelfthBlock44.checked PowerFiveHundredTwelfthBlock71.checked) (fork (s:=spec) (f:=⟨7822738,7962624⟩) PowerFiveHundredTwelfthBlock26.checked PowerFiveHundredTwelfthBlock53.checked PowerFiveHundredTwelfthBlock80.checked))))

def sheet : Sheet := ⟨spec,155026,table,checked⟩

theorem at_call {v d : ℕ} (hit : sheet.Call v d) :
    d%294912=7570 ∧ d<2^81*v :=
  ⟨(sheet.at_call hit).1,(sheet.at_call hit).2.1⟩

theorem whole {P : ℕ → Prop} (n : ℕ) (inv : ∀ j, P j ↔ P (shortcutStep j))
    (all : ∀ d, sheet.Call (155026+294912*n) d → Comparison P d) :
    Comparison P (155026+294912*n) :=
  sheet.whole (show (155026+294912*n)%294912=155026 by omega) inv all

#print axioms checked
#print axioms at_call
#print axioms whole
end CollatzConjecture.PowerFiveHundredTwelfthTable
