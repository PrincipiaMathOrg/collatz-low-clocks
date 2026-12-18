import Collatz.Community.Ledger.Row314CarrySixCatalog
namespace CollatzConjecture.Row314ShieldGateSlopes
open ThreeHeightSixGateCertificates (Form Gate)
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000

theorem census {f : Form} {gs : List Gate} (reg : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (0<g.form.slope)) = true := by
  cases reg <;> decide +kernel

theorem positive {f : Form} {gs : List Gate} (reg : Row314CarrySix.Book f gs) {g : Gate}
    (mem : g ∈ gs) : 0<g.form.slope :=
  of_decide_eq_true (List.all_eq_true.mp (census reg) g mem)

#print axioms positive
end CollatzConjecture.Row314ShieldGateSlopes
