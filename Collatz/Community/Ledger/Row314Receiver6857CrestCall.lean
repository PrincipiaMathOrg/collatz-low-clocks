import Collatz.Community.Ledger.Row314Receiver6857CrestClear
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog

namespace CollatzConjecture.Row314Receiver6857CrestClear
open ThreeHeightSixGateCertificates (Form Gate value)
set_option maxRecDepth 120000
set_option maxHeartbeats 240000000

theorem paired {f : Form} {gs : List Gate} (tag : Row314FootCallerCheap.Paired f gs) :
    gs.all (fun g => ok g.form)=true := by cases tag <;> decide +kernel

theorem nocall {t : ℕ} (h : Whole t) : ¬Row314FootCallerCheap.Called (value parentForm t) := by
  rintro ⟨f,gs,tag,g,mem,j,_,eqn⟩
  exact no_value (List.all_eq_true.mp (paired tag) g mem) h j eqn


#print axioms nocall
end CollatzConjecture.Row314Receiver6857CrestClear
