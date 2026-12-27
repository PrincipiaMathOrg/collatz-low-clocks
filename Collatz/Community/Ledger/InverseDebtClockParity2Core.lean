import Collatz.Community.Ledger.InverseDebtClockSubCore

/- Inverse debt (lean-e61be0fbb845) staged slice.
   Clock-parity layer: clock parities in K.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockParity2Core

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore

theorem clock_parity (K : ℕ) :
    Hclock K % 2 = (K + 1) % 2 ∧
    Rclock K % 2 = (K + 1) % 2 ∧
    (Hclock K + Rclock K) % 2 = 0 := by
  have h := clock_formulas K
  omega

theorem parity_package (K : ℕ) :
    (Hclock K + Rclock K) % 2 = 0 :=
  (clock_parity K).2.2

end CollatzConjecture.InverseDebtClockParity2Core
