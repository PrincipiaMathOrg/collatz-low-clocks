import Collatz.Community.Ledger.Row314Receiver6857CrestClear
import Collatz.Community.Ledger.Row314JointInteriorCore

namespace CollatzConjecture.Row314Receiver6857CrestClear
open ThreeHeightSixGateCertificates (Form Gate value)
set_option maxRecDepth 120000
set_option maxHeartbeats 240000000

theorem interiors {rs : List Row314FootInterior.Receipt} (tag : Row314JointInterior.PathData rs) :
    rs.all (fun r => ok r.gate.form)=true := by cases tag <;> decide +kernel

theorem noinside {t : ℕ} (h : Whole t) : ¬Row314JointInterior.Donors (value parentForm t) := by
  rintro ⟨rs,tag,r,mem,eqn⟩
  exact miss (List.all_eq_true.mp (interiors tag) r mem) h eqn


#print axioms noinside
end CollatzConjecture.Row314Receiver6857CrestClear
