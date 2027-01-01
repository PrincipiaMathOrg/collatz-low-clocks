import Collatz.Community.Ledger.InverseDebtClockMod5Core

/- Staged slice (lean-e61be0fbb845): clock square difference exact.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockSqDiffCore
open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore
theorem clock_sq_diff (K : ℕ) : Rclock K ^ 2 - Hclock K ^ 2 = 26 * (632 + 2 * K) := by
  have h := clock_formulas K; rw [h.1, h.2]
  have h2 : (329 + K) ^ 2 = (303 + K) ^ 2 + 26 * (632 + 2 * K) := by ring
  omega
theorem sq_diff_package (K : ℕ) : Rclock K ^ 2 - Hclock K ^ 2 = 26 * (632 + 2 * K) := clock_sq_diff K
end CollatzConjecture.InverseDebtClockSqDiffCore
