import Collatz.Community.Ledger.InverseDebtClockMod9Core

/- Staged slice (lean-e61be0fbb845): clock product exact formula.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockProdCore
open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore
theorem clock_prod (K : ℕ) : Hclock K * Rclock K = (K + 303) * (K + 329) := by
  have h := clock_formulas K; rw [h.1, h.2]; ring
theorem prod_package (K : ℕ) : Hclock K * Rclock K = (K + 303) * (K + 329) := clock_prod K
end CollatzConjecture.InverseDebtClockProdCore
