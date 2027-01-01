import Collatz.Community.Ledger.InverseDebtClockExactCore

/- Inverse debt (lean-e61be0fbb845) staged slice.
   Clock-sub layer: nat-sub clock identities.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockSubCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore

theorem clock_sub (K : ℕ) :
    Rclock K - 26 = Hclock K ∧
    Hclock K - 303 = K ∧ Rclock K - 329 = K := by
  have h := clock_formulas K
  omega

theorem sub_package (K : ℕ) :
    Rclock K - 26 = Hclock K :=
  (clock_sub K).1

end CollatzConjecture.InverseDebtClockSubCore
