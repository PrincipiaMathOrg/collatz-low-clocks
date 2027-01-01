import Collatz.Community.Ledger.InverseDebtClockParity2Core

/- Staged slice (lean-e61be0fbb845): clock residues mod 3.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockMod3Core
open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore
theorem clock_mod3 (K : ℕ) : Hclock K % 3 = K % 3 ∧ Rclock K % 3 = (K + 2) % 3 := by
  have h := clock_formulas K; omega
theorem mod3_package (K : ℕ) : Hclock K % 3 = K % 3 := (clock_mod3 K).1
end CollatzConjecture.InverseDebtClockMod3Core
