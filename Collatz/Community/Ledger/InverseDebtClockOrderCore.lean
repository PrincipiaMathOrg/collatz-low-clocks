import Collatz.Community.Ledger.InverseDebtClockShiftCore

/- Inverse debt (lean-e61be0fbb845), staged thirteenth
   slice. Clock-order layer: both clocks strictly
   increase with K, and Hclock K < Rclock K < Hclock
   (K+27). NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockOrderCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore

/-- Both clocks strictly increase in K. -/
theorem clocks_strictMono :
    StrictMono Hclock ∧ StrictMono Rclock := by
  constructor <;> intro a b hab <;>
    have h1 := clock_formulas a <;>
    have h2 := clock_formulas b <;> omega

/-- Clock sandwich at every K. -/
theorem clock_sandwich (K : ℕ) :
    Hclock K < Rclock K ∧ Rclock K < Hclock (K + 27) := by
  have h1 := clock_formulas K
  have h2 := clock_formulas (K + 27)
  omega

/-- Package: monotonicity and sandwich. -/
theorem order_package (K : ℕ) :
    StrictMono Hclock ∧ Hclock K < Rclock K :=
  ⟨clocks_strictMono.1, (clock_sandwich K).1⟩

end CollatzConjecture.InverseDebtClockOrderCore
