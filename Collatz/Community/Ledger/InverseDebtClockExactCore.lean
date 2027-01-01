import Collatz.Community.Ledger.InverseDebtClockStepCore

/- Inverse debt (lean-e61be0fbb845) staged slice.
   Clock-exact layer: exact clock formulas and sum.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockExactCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore

theorem clock_exact (K : ℕ) :
    Hclock K = 303 + K ∧ Rclock K = 329 + K ∧
    Hclock K + Rclock K = 632 + 2 * K := by
  have h := clock_formulas K
  omega

theorem exact_package (K : ℕ) :
    Hclock K + Rclock K = 632 + 2 * K :=
  (clock_exact K).2.2

end CollatzConjecture.InverseDebtClockExactCore
