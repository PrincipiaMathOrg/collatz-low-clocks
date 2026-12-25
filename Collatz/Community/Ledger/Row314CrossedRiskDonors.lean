import Collatz.Community.Ledger.Row314CrossedRiskCore
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneBooks

namespace CollatzConjecture.Row314CrossedRiskDonors

open Row314CrossedRiskCore (srcVal InRiskClasses formOK formOK_sound)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem used_ok {rs} (used : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => formOK r.gate.form) = true := by
  cases used <;> decide +kernel

theorem sixDonor_in_classes {z : ℕ}
    (donor : Row314TwoFamilyIndependentOne.SixDonor (srcVal z)) : InRiskClasses z := by
  obtain ⟨_, rs, used, r, hr, t, eq⟩ := donor
  have ok := List.all_eq_true.mp (used_ok used) r hr
  exact formOK_sound ok eq

#print axioms used_ok
#print axioms sixDonor_in_classes

end CollatzConjecture.Row314CrossedRiskDonors
