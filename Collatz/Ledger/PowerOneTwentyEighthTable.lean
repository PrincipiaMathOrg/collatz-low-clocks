import Collatz.Ledger.PowerOneTwentyEighthBlock0
import Collatz.Ledger.PowerOneTwentyEighthBlock1
import Collatz.Ledger.PowerOneTwentyEighthBlock2
import Collatz.Ledger.PowerOneTwentyEighthBlock3
import Collatz.Ledger.PowerOneTwentyEighthBlock4
import Collatz.Ledger.PowerOneTwentyEighthBlock5
import Collatz.Ledger.PowerOneTwentyEighthBlock6
import Collatz.Ledger.PowerOneTwentyEighthBlock7
import Collatz.Ledger.PowerOneTwentyEighthBlock8
import Collatz.Ledger.PowerOneTwentyEighthBlock9
import Collatz.Ledger.PowerOneTwentyEighthBlock10
import Collatz.Ledger.PowerOneTwentyEighthBlock11
import Collatz.Ledger.PowerOneTwentyEighthBlock12
import Collatz.Ledger.PowerOneTwentyEighthBlock13
import Collatz.Ledger.PowerOneTwentyEighthBlock14
import Collatz.Ledger.PowerOneTwentyEighthBlock15
import Collatz.Ledger.PowerOneTwentyEighthBlock16
import Collatz.Ledger.PowerOneTwentyEighthBlock17
import Collatz.Ledger.PowerOneTwentyEighthBlock18
import Collatz.Ledger.PowerOneTwentyEighthBlock19
import Collatz.Ledger.PowerOneTwentyEighthBlock20
import Collatz.Ledger.PowerOneTwentyEighthBlock21
import Collatz.Ledger.PowerOneTwentyEighthBlock22
import Collatz.Ledger.PowerOneTwentyEighthBlock23
import Collatz.Ledger.PowerOneTwentyEighthBlock24
import Collatz.Ledger.PowerOneTwentyEighthBlock25
import Collatz.Ledger.PowerOneTwentyEighthBlock26

/-! Assemble the complete ternary cover in least-significant trit order. -/
namespace CollatzConjecture.PowerOneTwentyEighthTable
open PowerRayTable (Spec Sheet check fork)
open PowerHalfTable (Tree Comparison)
set_option maxHeartbeats 520000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 8192

def spec : Spec := ⟨13,73728,7570,2^88⟩

def table : Tree :=
  (.split
    (.split
      (.split PowerOneTwentyEighthBlock0.table PowerOneTwentyEighthBlock9.table PowerOneTwentyEighthBlock18.table)
      (.split PowerOneTwentyEighthBlock3.table PowerOneTwentyEighthBlock12.table PowerOneTwentyEighthBlock21.table)
      (.split PowerOneTwentyEighthBlock6.table PowerOneTwentyEighthBlock15.table PowerOneTwentyEighthBlock24.table))
    (.split
      (.split PowerOneTwentyEighthBlock1.table PowerOneTwentyEighthBlock10.table PowerOneTwentyEighthBlock19.table)
      (.split PowerOneTwentyEighthBlock4.table PowerOneTwentyEighthBlock13.table PowerOneTwentyEighthBlock22.table)
      (.split PowerOneTwentyEighthBlock7.table PowerOneTwentyEighthBlock16.table PowerOneTwentyEighthBlock25.table))
    (.split
      (.split PowerOneTwentyEighthBlock2.table PowerOneTwentyEighthBlock11.table PowerOneTwentyEighthBlock20.table)
      (.split PowerOneTwentyEighthBlock5.table PowerOneTwentyEighthBlock14.table PowerOneTwentyEighthBlock23.table)
      (.split PowerOneTwentyEighthBlock8.table PowerOneTwentyEighthBlock17.table PowerOneTwentyEighthBlock26.table)))

theorem checked : check spec ⟨44434,73728⟩ table=true :=
  (fork (s:=spec) (f:=⟨44434,73728⟩)
    (fork (s:=spec) (f:=⟨44434,221184⟩)
      (fork (s:=spec) (f:=⟨44434,663552⟩) PowerOneTwentyEighthBlock0.checked PowerOneTwentyEighthBlock9.checked PowerOneTwentyEighthBlock18.checked)
      (fork (s:=spec) (f:=⟨265618,663552⟩) PowerOneTwentyEighthBlock3.checked PowerOneTwentyEighthBlock12.checked PowerOneTwentyEighthBlock21.checked)
      (fork (s:=spec) (f:=⟨486802,663552⟩) PowerOneTwentyEighthBlock6.checked PowerOneTwentyEighthBlock15.checked PowerOneTwentyEighthBlock24.checked))
    (fork (s:=spec) (f:=⟨118162,221184⟩)
      (fork (s:=spec) (f:=⟨118162,663552⟩) PowerOneTwentyEighthBlock1.checked PowerOneTwentyEighthBlock10.checked PowerOneTwentyEighthBlock19.checked)
      (fork (s:=spec) (f:=⟨339346,663552⟩) PowerOneTwentyEighthBlock4.checked PowerOneTwentyEighthBlock13.checked PowerOneTwentyEighthBlock22.checked)
      (fork (s:=spec) (f:=⟨560530,663552⟩) PowerOneTwentyEighthBlock7.checked PowerOneTwentyEighthBlock16.checked PowerOneTwentyEighthBlock25.checked))
    (fork (s:=spec) (f:=⟨191890,221184⟩)
      (fork (s:=spec) (f:=⟨191890,663552⟩) PowerOneTwentyEighthBlock2.checked PowerOneTwentyEighthBlock11.checked PowerOneTwentyEighthBlock20.checked)
      (fork (s:=spec) (f:=⟨413074,663552⟩) PowerOneTwentyEighthBlock5.checked PowerOneTwentyEighthBlock14.checked PowerOneTwentyEighthBlock23.checked)
      (fork (s:=spec) (f:=⟨634258,663552⟩) PowerOneTwentyEighthBlock8.checked PowerOneTwentyEighthBlock17.checked PowerOneTwentyEighthBlock26.checked)))

def sheet : Sheet := ⟨spec,44434,table,checked⟩

theorem at_call {v d : ℕ} (hit : sheet.Call v d) :
    d%73728=7570 ∧ d<2^88*v :=
  ⟨(sheet.at_call hit).1,(sheet.at_call hit).2.1⟩

theorem whole {P : ℕ → Prop} (n : ℕ) (inv : ∀ j, P j ↔ P (shortcutStep j))
    (all : ∀ d, sheet.Call (44434+73728*n) d → Comparison P d) :
    Comparison P (44434+73728*n) :=
  sheet.whole (show (44434+73728*n)%73728=44434 by omega) inv all

#print axioms checked
#print axioms at_call
#print axioms whole
end CollatzConjecture.PowerOneTwentyEighthTable
