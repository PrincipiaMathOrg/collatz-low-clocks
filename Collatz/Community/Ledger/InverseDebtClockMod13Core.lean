import Collatz.Community.Ledger.InverseDebtClockMod11Core

/- Staged slice (lean-e61be0fbb845): clock residues mod 13.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockMod13Core
open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore
theorem clock_mod13 (K : ℕ) : Hclock K % 13 = (K + 4) % 13 ∧ Rclock K % 13 = (K + 4) % 13 := by
  have h := clock_formulas K; omega
theorem mod13_package (K : ℕ) : Hclock K % 13 = (K + 4) % 13 := (clock_mod13 K).1
end CollatzConjecture.InverseDebtClockMod13Core
