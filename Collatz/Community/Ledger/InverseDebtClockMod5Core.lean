import Collatz.Community.Ledger.InverseDebtClockSumCore

/- Staged slice (lean-e61be0fbb845): clock residues mod 5.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockMod5Core
open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore
theorem clock_mod5 (K : ℕ) : Hclock K % 5 = (K + 3) % 5 ∧ Rclock K % 5 = (K + 4) % 5 := by
  have h := clock_formulas K; omega
theorem mod5_package (K : ℕ) : Hclock K % 5 = (K + 3) % 5 := (clock_mod5 K).1
end CollatzConjecture.InverseDebtClockMod5Core
