import Collatz.Community.Ledger.InverseDebtClockMod4Core

/- Staged slice (lean-e61be0fbb845): clock sum exact formula.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockSumCore
open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore
theorem clock_sum (K : ℕ) : Hclock K + Rclock K = 632 + 2 * K ∧ (Hclock K + Rclock K) / 2 = 316 + K := by
  have h := clock_formulas K; omega
theorem sum_package (K : ℕ) : Hclock K + Rclock K = 632 + 2 * K := (clock_sum K).1
end CollatzConjecture.InverseDebtClockSumCore
